//! Open an archive by classifying the bytes returned from the first positioned read.

use super::{header, layout};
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
                    Ok(()) => match header::format(call.2) {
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
    let Some(thin) = header::format_of(&magic) else {
        return Ok(None);
    };
    Ok(Some(Archive { size, thin, read }))
}
