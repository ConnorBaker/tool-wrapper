//! Verify the public archive opener and its physical header visitor dispatch.

use crate::{header, layout};
use header::MemberHeader;
use std::ops::ControlFlow;
use vstd::{assert_seqs_equal, prelude::*};

macro_rules! native {
    ($file:literal) => {
        include!(concat!(env!("NATIVE_ARCHIVE_API"), "/", $file, ".rs"))
    };
}
include! { concat!(env!("NATIVE_ARCHIVE_API"), "/layout.rs") }
include! { concat!(env!("NATIVE_ARCHIVE_METADATA"), "/constants.rs") }

verus! {

spec fn date_span(field:Seq<u8>, start:int, end:int) -> bool {
    &&& 0 <= start <= end <= field.len()
    &&& forall|i:int| 0 <= i < start ==> header::space(#[trigger] field[i])
    &&& header::trimmed(field.skip(start),end-start)
    &&& if start == end { start == field.len() } else { !header::space(field[start]) }
}

fn ascii_space(byte:u8) -> (r:bool)
    ensures r == header::space(byte),
{ native!("ascii_space") }

fn trim_ascii_start(input:&[u8]) -> (r:&[u8])
    ensures
        r.len() <= input.len(),
        r@ == input@.skip(input.len() as int-r.len()),
        forall|i:int| 0 <= i < input.len()-r.len() ==> header::space(#[trigger] input@[i]),
        r.len() > 0 ==> !header::space(r@[0]),
{ native!("trim_ascii_start") }

fn trim_ascii_end(input:&[u8]) -> (r:&[u8])
    ensures header::trimmed(input@,r.len() as int), r@ == input@.take(r.len() as int),
{ native!("trim_ascii_end") }

fn trim_ascii(input:&[u8]) -> (r:&[u8])
    ensures exists|lo:int,hi:int| #[trigger] date_span(input@,lo,hi) && r@ == input@.subrange(lo,hi),
{ native!("trim_ascii") }

impl MemberHeader<'_> {
    fn date(&self) -> (r:&[u8])
        ensures exists|lo:int,hi:int| #[trigger] date_span(self.fields@.subrange(16,28),lo,hi)
            && r@ == self.fields@.subrange(16+lo,16+hi),
    {
        let result = native!("date");
        proof {
            let field = self.fields@.subrange(16,28);
            let (lo,hi) = choose|lo:int,hi:int| #[trigger] date_span(field,lo,hi)
                && result@ == field.subrange(lo,hi);
            assert(result@ =~= self.fields@.subrange(16+lo,16+hi));
        }
        result
    }
}

pub(crate) proof fn archive_identifiers()
    ensures THIN_MAGIC@[0] == b'!', THIN_MAGIC@[2] == b't', MAGIC@[2] == b'a',
{}

type MagicCall<R,E> = (R,R,Seq<u8>,Result<(),E>);

spec fn format(bytes:Seq<u8>) -> Option<bool> {
    if bytes == MAGIC@ { Some(false) }
    else if bytes == THIN_MAGIC@ { Some(true) }
    else { None }
}

#[verifier::prophetic]
spec fn called<R:FnMut(u64,&mut [u8])->Result<(),E>,E>(call: MagicCall<R,E>) -> bool {
    let (before,after,bytes,reply) = call;
    exists|cb:&mut R, buf:&mut [u8]| #[trigger] cb.ensures((0,buf),reply)
        && *cb == before && *final(cb) == after
        && buf@ == Seq::new(8,|_| 0u8) && final(buf)@ == bytes
}

fn observe<R:FnMut(u64,&mut [u8])->Result<(),E>,E>(
    read: &mut R, at:u64, buf:&mut [u8], observed: &mut Ghost<Option<MagicCall<R,E>>>,
) -> (r: Result<(),E>)
    requires at == 0, old(observed)@ is None, old(buf)@ == Seq::new(8,|_| 0u8),
        forall|cb:&mut R, slot:&mut [u8]| *cb == *old(read)
            && slot@ == old(buf)@ ==> #[trigger] cb.requires((at,slot)),
    ensures
        final(observed)@ == Some((*old(read),*final(read),final(buf)@,r)),
        called((*old(read),*final(read),final(buf)@,r)),
{
    let actual = &mut *read;
    let r = layout::fill_buffer(actual,at,buf);
    proof {
        let call = (*old(read),*read,buf@,r);
        assert(called(call));
        *observed = Ghost(Some(call));
    }
    r
}

fn open<R:FnMut(u64,&mut [u8])->Result<(),E>,E>(
    size:u64, mut read:R, observed:&mut Ghost<Option<MagicCall<R,E>>>,
) -> (result: Result<Option<Archive<R>>,E>)
    requires old(observed)@ is None,
        size >= 8 ==> forall|cb:&mut R, buf:&mut [u8]| *cb == read
            && buf@ == Seq::new(8,|_| 0u8) ==> #[trigger] cb.requires((0,buf)),
    ensures
        if size < 8 { final(observed)@ is None && result == Ok(None) }
        else {
            final(observed)@ matches Some(call) && call.0 == read && called(call)
                && match call.3 {
                    Err(error) => result == Err(error),
                    Ok(()) => match format(call.2) {
                        None => result == Ok(None),
                        Some(thin) => result matches Ok(Some(archive)) &&
                            archive.size == size && archive.thin == thin && archive.read == call.1,
                    },
                }
        },
{ native!("open") }

impl<R:FnMut(u64,&mut [u8])->Result<(),E>,E> Archive<R> {
    fn visit_headers<F:FnMut(&MemberHeader<'_>)->Result<ControlFlow<()>,E>,M:Fn()->E>(
        &mut self, visit:&mut F, malformed:M,
    ) -> (result: Result<ControlFlow<()>,E>)
        requires old(self).size >= 8, malformed.requires(()),
            layout::accepts_headers::<E,R,F>(8,old(self).size),
        ensures final(self).size == old(self).size, final(self).thin == old(self).thin,
            exists|events:Seq<layout::HeaderEvent<E>>|
                #[trigger] layout::calls(old(self).read,*old(visit),final(self).read,*final(visit),events)
                && match layout::cursor(events,8,old(self).size,old(self).thin) {
                    Some(layout::Cursor::End(reply)) => result == reply,
                    Some(layout::Cursor::Malformed) => result matches Err(e) && malformed.ensures((),e),
                    _ => false,
                },
    { native!("headers") }
}

}

#[cfg(pinned_archive)]
#[path = "archive_thin_api.rs"]
mod thin_api;

// Follow the resolved borrow to the callback. Relative pointer displacement
// distinguishes two equally spelled names in one retained GNU table.
#[cfg(pinned_elf)]
mod name_borrow {
    use crate::{
        bytes::first,
        elf_wire_admission::{MemoryViews, slice_index},
        header,
        index::{self, Indexed},
        metadata_cache::{Placement, Slice},
        thin::{self, Members},
    };
    use vstd::prelude::*;

    verus! {
        spec fn borrowed<'a,V:MemoryViews<'a>>(name:Slice<'a>,source:&'a[u8],offset:int) -> bool {
            &&& V::byte_pointer(name)@.addr == V::data(source)@.addr + offset
            &&& V::byte_pointer(name)@.provenance == V::data(source)@.provenance
        }

        fn table_path<'a,V:MemoryViews<'a>>(table:&'a[u8], at:u64) -> (r:Option<Slice<'a>>)
            ensures index::table_entry(table@,at) == match r {Some(name) => Some(name@),None => None},
                r matches Some(name) ==> borrowed::<V>(name,table,at as int),
        { native!("table_path") }

        fn path<'a,V:MemoryViews<'a>>(entry:&'a Indexed,table:&'a[u8],candidate:&[u8])
            -> (r:Option<Slice<'a>>)
            ensures r.is_some() == index::named(entry.raw@.take(16),table@,candidate@),
                r matches Some(name) ==> name@ == candidate@ && if entry.raw@[0] == 47 {
                    borrowed::<V>(name,table,index::name_offset(entry.raw@.take(16)))
                } else { borrowed::<V>(name,&entry.raw,0) },
        { native!("path") }

        spec fn table_offset(entry:&Indexed) -> Option<int> {
            let field = entry.raw@.take(16);
            match index::nested_offset(field) {
                Some(offset) => Some(offset as int),
                None if field[0] == 47 => Some(index::name_offset(field)),
                None => None,
            }
        }

        spec fn selected<'a,V:MemoryViews<'a>>(entry:&'a Indexed,table:&'a[u8],name:Slice<'a>) -> bool {
            match table_offset(entry) {
                Some(at) => borrowed::<V>(name,table,at),
                None => borrowed::<V>(name,&entry.raw,0),
            }
        }

        fn resolve<'a,V:MemoryViews<'a>,O:Members>(obj:&O,entry:&'a Indexed,table:&'a[u8])
            -> (r:Option<Slice<'a>>)
            ensures thin::resolution(*entry,table@,obj.candidates()) == match r {Some(name) => Some(name@),None => None},
                r matches Some(name) ==> selected::<V>(entry,table,name),
        { native!("resolve") }

        fn visit_path<'a,F:FnOnce(Slice<'a>)>(visitor:F,path:Slice<'a>)
            requires visitor.requires((path,)),
            ensures visitor.ensures((path,),()),
        { native!("visit_path") }

        fn deliver<'a,V:MemoryViews<'a>,O:Members,F:FnMut(Slice<'a>),S:index::TableIo>(
            obj:&O,header:&'a Indexed,table:&'a[u8],visitor:&mut F,
            owner:Ghost<&index::Table>, source:Ghost<&S>,
        ) -> (r:bool)
            requires index::received(source@.history(),owner@),
                // Only a table selection needs the live Vec's shared data address.
                table@ == owner@.bytes@, table.len() > 0 && table_offset(header) is Some ==>
                    V::data(table)@.addr == S::Placement::allocation(&owner@.bytes),
                forall|cb:&mut F,name:Slice<'a>| selected::<V>(header,table,name)
                    && thin::resolution(*header,table@,obj.candidates()) == Some(name@) ==> #[trigger] cb.requires((name,)),
            ensures r == thin::resolution(*header,table@,obj.candidates()).is_some(),
                if r {
                    exists|cb:&mut F,name:Slice<'a>| #[trigger] cb.ensures((name,),()) &&
                        *cb == *old(visitor) && *final(cb) == *final(visitor) &&
                        selected::<V>(header,table,name) && thin::resolution(*header,table@,obj.candidates()) == Some(name@) &&
                        (table_offset(header) matches Some(at) ==>
                            (source@.history().last() matches index::Read::Table(_,_,Ok(bytes)) &&
                                V::byte_pointer(name)@.addr == S::Placement::allocation(&bytes) + at))
                } else { *final(visitor) == *old(visitor) },
        { native!("deliver") }
    }
}
