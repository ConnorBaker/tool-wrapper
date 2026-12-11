//! Wire meaning of names in common archive headers.

use super::{Decoded, Error, ReadRegion, ReadSize, Reader, Table};
use crate::bytes;
#[path = "archive_leaves.rs"]
#[verus_verify]
mod leaves;
use leaves::{inline_end, inline_name, number, parse_u64_digits};
use vstd::prelude::*;
#[path = "archive_search.rs"]
mod search;

verus! {

// Verus slice equality describes contents. File coordinates accompany each
// name through header/table selection and the public adapter's path check.
pub(super) open(super) spec fn slice<'a>(s:Seq<u8>) -> &'a [u8] { choose|a:&[u8]| a@ == s }

spec fn first2(s:Seq<u8>,a:u8,b:u8) -> int {
    vstd::math::min(bytes::position(s,a),bytes::position(s,b))
}
}

mod memchr {
    use super::*;
    verus! {
        pub(super) fn memchr(a:u8,s:&[u8]) -> (r:Option<usize>)
            ensures 0 <= bytes::position(s@,a) <= s.len(), r == (if bytes::position(s@,a) < s.len() {Some(bytes::position(s@,a) as usize)} else {None}),
        {
            let r = search::portable_one(s,0,a);
            proof { search::domain_result(s@,a,a,r); }
            r
        }
        pub(super) fn memchr2(a:u8,b:u8,s:&[u8]) -> (r:Option<usize>)
            ensures 0 <= first2(s@,a,b) <= s.len(), r == (if first2(s@,a,b) < s.len() {Some(first2(s@,a,b) as usize)} else {None}),
                r matches Some(p) ==> p < s.len() && (s@[p as int] == a || s@[p as int] == b),
        {
            let r = search::portable(s,0,a,b);
            proof { search::domain_result(s@,a,b,r); }
            r
        }
    }
}

verus! {
spec fn sysv(field:Seq<u8>, table:Seq<u8>) -> Option<Seq<u8>> {
    match number(field) {
        Some(at) if at <= usize::MAX && at <= table.len() => {
            let suffix = table.skip(at as int);
            let end = first2(suffix,10,0);
            if end >= suffix.len() {None}
            else if suffix[end] == 0 {Some(suffix.take(end))}
            else if end > 0 && suffix[end-1] == 47 {Some(suffix.take(end-1))}
            else {None}
        },
        _ => None,
    }
}
fn parse_sysv_extended_name<'a>(digits:&[u8],names:&'a[u8]) -> (r:Result<&'a[u8],()>)
    ensures match r {Ok(n) => sysv(digits@,names@) == Some(n@), Err(()) => sysv(digits@,names@) is None},
{
    include!(concat!(env!("OBJECT_ARCHIVE_FIELDS"),"/sysv_full.rs"))
}
fn parse_bsd_extended_name<'a,R:Reader<'a>>(digits:&[u8],data:R,offset:&mut u64,size:&mut u64) -> (r:Result<&'a[u8],()>)
    ensures match number(digits@) {
        Some(len) if len <= *old(size) => {
            &&& *final(size) as int == *old(size) as int - len
            &&& match data.region(*old(offset),len) {
                Ok(bs) => r == Ok(slice(bs@.take(bytes::position(bs@,0)))) && *final(offset) as int == *old(offset) as int + len,
                Err(()) => r is Err && *final(offset) == *old(offset),
            }
        },
        _ => r is Err && *final(offset) == *old(offset) && *final(size) == *old(size),
    },
{
    let got = include!(concat!(env!("OBJECT_ARCHIVE_FIELDS"),"/bsd_name.rs"));
    proof { if let Ok(name) = got {
        let bs = data.region(*old(offset),number(digits@)->Some_0)->Ok_0;
        let p = bytes::position(bs@,0);
        assert(name@ =~= bs@.take(p));
        assert(slice(name@) == name);
    } }
    got
}

spec fn resolved<'a,R:Reader<'a>>(data:R,field:Seq<u8>,at:u64,size:u64,table:Seq<u8>) -> Result<Decoded<'a>,Error> {
    let decoded = |name:Seq<u8>, n:int| Decoded {name:slice(name),header_file_size:size,file_size:(size-n) as u64,file_offset:(at+n) as u64};
    if field[0] == 47 && 48 <= field[1] <= 57 {
        match sysv(field.skip(1),table) {
            Some(s) => Ok(decoded(s,0)), None => Err(Error("Invalid archive extended name offset")),
        }
    } else if field.take(3) == b"#1/"@ && 48 <= field[3] <= 57 {
        match number(field.skip(3)) {
            Some(n) if n <= size && data.region(at,n) is Ok => {
                let content = data.region(at,n)->Ok_0@;
                Ok(decoded(content.take(bytes::position(content,0)),n as int))
            },
            _ => Err(Error("Invalid archive extended name length")),
        }
    } else {
        let end = if field[0] == 47 {bytes::position(field,32)} else {inline_end(field)};
        Ok(decoded(field.take(end),0))
    }
}
pub(super) closed spec fn fields<'a,R:Reader<'a>>(data:R,raw:&'a[u8],at:u64,names:Table<'a>) -> Result<Decoded<'a>,Error> {
    if raw@.subrange(58,60) != b"`\n"@ {Err(Error("Invalid archive terminator"))}
    else {match number(raw@.subrange(48,58)) {
        None => Err(Error("Invalid archive member size")),
        Some(size) => resolved(data,raw@.take(16),at,size,names.bytes@),
    }}
}
struct Header<'a> {name:&'a[u8],size:&'a[u8],terminator:&'a[u8]}
}
mod archive {
    use vstd::prelude::*;
    verus! {pub(super) const TERMINATOR: &[u8;2] = b"`\n";}
}
verus! {
pub(super) fn decode<'a,R:Reader<'a>>(data:R,raw:&'a[u8],at:u64,table:Table<'a>) -> (r:Result<Decoded<'a>,Error>)
    requires raw.len() == 60,
    ensures r == fields(data,raw,at,table),
{
    broadcast use super::eq_views;
    let header = Header {name:&raw[..16],size:&raw[48..58],terminator:&raw[58..]};
    assert(raw@.take(16) =~= header.name@);
    assert(header.terminator@ =~= raw@.subrange(58,60));
    assert(header.name@.take(3) =~= header.name@.subrange(0,3));
    assert(header.name@.skip(1) =~= header.name@.subrange(1,16));
    assert(header.name@.skip(3) =~= header.name@.subrange(3,16));
    let names = table.bytes;
    let offset = &at;
    let got: Result<Decoded,Error> = include!(concat!(env!("OBJECT_ARCHIVE_FIELDS"),"/fields.rs"));
    proof { if let Ok(f) = got {
        assert(slice(f.name@) == f.name);
        let fld = header.name@;
        if fld[0] == 47 && 48 <= fld[1] <= 57 {
            assert(sysv(fld.skip(1),names@) == Some(f.name@));
        } else if fld.take(3) == b"#1/"@ && 48 <= fld[3] <= 57 {
            let len = number(fld.skip(3))->Some_0;
            assert(data.region(at,len) is Ok);
        } else {
            let end = if fld[0] == 47 {bytes::position(fld,32)} else {inline_end(fld)};
            assert(f.name@ =~= fld.take(end));
        }
    } }
    got
}
}
