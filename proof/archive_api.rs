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
        forall|cb:&mut R, slot:&mut [u8]| #[trigger] cb.requires((at,slot)),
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
        forall|cb:&mut R, buf:&mut [u8]| #[trigger] cb.requires((0,buf)),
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
            forall|cb:&mut R, at:u64, buf:&mut [u8]| #[trigger] cb.requires((at,buf)),
            forall|cb:&mut F, arg:&MemberHeader| #[trigger] cb.requires((arg,)),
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
