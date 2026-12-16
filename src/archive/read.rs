//! Open an archive by classifying the bytes returned from the first positioned read.

use super::{
    header::{MAGIC, MemberHeader, THIN_MAGIC},
    layout,
};
use std::ops::ControlFlow;
#[cfg(verus_keep_ghost)]
use vstd::{assert_seqs_equal, prelude::*};

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const MAGIC_SIZE: u64 = 8;

/// A read-only view of an archive. The reader fills the requested range.
pub struct Archive<R> {
    pub(super) size: u64,
    pub(super) thin: bool,
    pub(super) read: R,
}

verus! {
pub(super) type MagicCall<R,E> = (R,R,Seq<u8>,Result<(),E>);

pub(super) closed spec fn format(bytes:Seq<u8>) -> Option<bool> {
    if bytes == MAGIC@ { Some(false) }
    else if bytes == THIN_MAGIC@ { Some(true) }
    else { None }
}

#[verifier::prophetic]
pub(super) closed spec fn called<R:FnMut(u64,&mut [u8])->Result<(),E>,E>(call: MagicCall<R,E>) -> bool {
    let (before,after,bytes,reply) = call;
    exists|cb:&mut R, buf:&mut [u8]| #[trigger] cb.ensures((0,buf),reply)
        && *cb == before && *final(cb) == after
        && buf@ == Seq::new(8,|_| 0u8) && final(buf)@ == bytes
}

}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires at == 0, old(observed)@ is None, old(buf)@ == Seq::new(8,|_| 0u8),
        forall|cb:&mut R, slot:&mut [u8]| *cb == *old(read)
            && slot@ == old(buf)@ ==> #[trigger] cb.requires((at,slot)),
    ensures
        final(observed)@ == Some((*old(read),*final(read),final(buf)@,r)),
        called((*old(read),*final(read),final(buf)@,r)),
))]
fn observe<R: FnMut(u64, &mut [u8]) -> Result<(), E>, E>(
    read: &mut R,
    at: u64,
    buf: &mut [u8],
    #[cfg(verus_keep_ghost)] observed: &mut Ghost<Option<MagicCall<R, E>>>,
) -> Result<(), E> {
    let actual = &mut *read;
    let r = layout::fill_buffer(actual, (at, &mut *buf));
    proof! {
        let call = (*old(read),*read,buf@,r);
        assert(called(call));
        *observed = Ghost(Some(call));
    }
    r
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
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
))]
pub(super) fn open_read<R: FnMut(u64, &mut [u8]) -> Result<(), E>, E>(
    size: u64,
    mut read: R,
    #[cfg(verus_keep_ghost)] observed: &mut Ghost<Option<MagicCall<R, E>>>,
) -> Result<Option<Archive<R>>, E> {
    if size < MAGIC_SIZE {
        return Ok(None);
    }
    let mut magic = [0; MAGIC_SIZE as usize];
    proof! { assert_seqs_equal!(magic@ == Seq::new(8, |_| 0u8)); }
    observe(
        &mut read,
        0,
        &mut magic,
        #[cfg(verus_keep_ghost)]
        observed,
    )?;
    let thin = if crate::bytes::equal(&magic, &MAGIC) {
        false
    } else if crate::bytes::equal(&magic, &THIN_MAGIC) {
        true
    } else {
        return Ok(None);
    };
    Ok(Some(Archive { size, thin, read }))
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires old(archive).size >= 8, malformed.requires(()),
            layout::accepts_headers::<E,R,F>(8,old(archive).size),
        ensures final(archive).size == old(archive).size, final(archive).thin == old(archive).thin,
            exists|events:Seq<layout::HeaderEvent<E>>|
                #[trigger] layout::calls(old(archive).read,*old(visit),final(archive).read,*final(visit),events)
                && match layout::cursor(events,8,old(archive).size,old(archive).thin) {
                    Some(layout::Cursor::End(reply)) => result == reply,
                    Some(layout::Cursor::Malformed) => result matches Err(e) && malformed.ensures((),e),
                    _ => false,
                },
))]
pub(super) fn headers_read<R, E, F, M>(
    archive: &mut Archive<R>,
    visit: &mut F,
    malformed: M,
) -> Result<ControlFlow<()>, E>
where
    R: FnMut(u64, &mut [u8]) -> Result<(), E>,
    F: FnMut(&MemberHeader<'_>) -> Result<ControlFlow<()>, E>,
    M: Fn() -> E,
{
    layout::visit_headers(
        &mut archive.read,
        visit,
        MAGIC_SIZE,
        archive.size,
        archive.thin,
        malformed,
    )
}

// Convert only a range contained in the declared archive into a buffer length.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        Some(len) => len == count && start as int + count <= size,
        None => count > usize::MAX || start as int + count > size,
    },
))]
pub(super) fn table_length(size: u64, start: u64, count: u64) -> Option<usize> {
    if start.checked_add(count)? > size {
        return None;
    }
    usize::try_from(count).ok()
}
