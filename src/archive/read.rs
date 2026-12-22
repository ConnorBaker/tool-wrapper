//! Open an archive by classifying the bytes returned from the first positioned read.

use super::header;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const MAGIC_SIZE: u64 = 8;

/// A read-only view of an archive. The reader fills the requested range.
pub struct Archive<R> {
    pub(super) size: u64,
    pub(super) thin: bool,
    pub(super) read: R,
}

verus! {
    // A successful positioned read returns exactly the bytes left by the caller.
    // On error the caller still observes its own state change and retains its error.
    #[verifier::prophetic]
    pub(super) open spec fn read_call<const N:usize, E, R: FnMut(u64, &mut [u8]) -> Result<(), E>>(
        before:R, after:R, offset:u64, result:Result<[u8;N],E>,
    ) -> bool {
        exists|cb:&mut R, buf:&mut [u8], reply:Result<(),E>|
            #[trigger] cb.ensures((offset,buf),reply) && *cb == before && *final(cb) == after
            && buf@ == Seq::<u8>::new(N as nat,|_| 0u8)
            && match (reply,result) {
                (Ok(()),Ok(raw)) => final(buf)@ == raw@,
                (Err(e),Err(returned)) => returned == e,
                _ => false,
            }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|cb:&mut R, buf:&mut [u8]| *cb == *old(read)
        && buf@ == Seq::<u8>::new(N as nat,|_| 0u8) ==> #[trigger] cb.requires((offset,buf)),
    ensures read_call(*old(read),*final(read),offset,result),
))]
pub(super) fn read_block<const N: usize, E, R: FnMut(u64, &mut [u8]) -> Result<(), E>>(
    read: &mut R,
    offset: u64,
) -> Result<[u8; N], E> {
    let mut raw = [0; N];
    let buffer: &mut [u8] = &mut raw;
    proof_decl! { let ghost before = *read; }
    proof! { assert(buffer@ =~= Seq::<u8>::new(N as nat,|_| 0u8)); }
    let actual = &mut *read;
    let reply = crate::invoke::two(actual, (offset, &mut *buffer));
    proof_decl! { let ghost destination=buffer@; }
    let r = match reply {
        Ok(()) => Ok(raw),
        Err(e) => Err(e),
    };
    proof! {
        let (cb,buf) = choose|cb:&mut R, buf:&mut [u8]| #[trigger] cb.ensures((offset,buf),reply)
            && *cb == before && *final(cb) == *read && buf@ == Seq::<u8>::new(N as nat,|_| 0u8) && final(buf)@ == destination;
        assert(r matches Ok(bytes) ==> bytes@ == destination);
        assert(read_call(before,*read,offset,r));
    }
    r
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires old(observed)@ is None, size >= 8 ==> forall|cb:&mut R, buf:&mut [u8]| *cb == read
        && buf@ == Seq::new(8,|_| 0u8) ==> #[trigger] cb.requires((0,buf)),
    ensures
        if size < 8 { final(observed)@ is None && result == Ok(None) }
        else {
            final(observed)@ matches Some((after,reply)) && read_call(read,after,0,reply)
                && match reply {
                    Err(error) => result == Err(error),
                    Ok(bytes) => match header::format(bytes@) {
                        None => result == Ok(None),
                        Some(thin) => result matches Ok(Some(archive)) &&
                            archive.size == size && archive.thin == thin && archive.read == after,
                    },
                }
        },
))]
pub(super) fn open_read<R: FnMut(u64, &mut [u8]) -> Result<(), E>, E>(
    size: u64,
    mut read: R,
    #[cfg(verus_keep_ghost)] observed: &mut Ghost<Option<(R, Result<[u8; 8], E>)>>,
) -> Result<Option<Archive<R>>, E> {
    if size < MAGIC_SIZE {
        return Ok(None);
    }
    let reply = read_block(&mut read, 0);
    proof! { *observed = Ghost(Some((read,reply))); }
    let magic = reply?;
    let Some(thin) = header::format_of(&magic) else {
        return Ok(None);
    };
    Ok(Some(Archive { size, thin, read }))
}
