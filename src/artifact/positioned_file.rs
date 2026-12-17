//! An admitted file's positioned reads use the same descriptor as its snapshot.

#[cfg(verus_keep_ghost)]
use crate::{
    elf_exact_read::{Call, read_receipt},
    installed_open::slot,
    metadata_cache::history::ReadFailure,
    std_wait::io_errno,
    transfers,
};
use std::{fs::File, io, os::unix::fs::FileExt};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    #[verus::trusted]
    pub type Reads = (Seq<Call>,nat);

    // The admitted open description still refers to this image during the read.
    #[verus::trusted]
    pub uninterp spec fn stable_image(file: &File, image: Seq<u8>) -> bool;

    #[verus::trusted(spec)]
    pub(crate) open spec fn outcome(result: io::Result<()>) -> Result<(),ReadFailure> {
        match result {
            Ok(()) => Ok(()),
            Err(e) => match io_errno(&e) {
                Some(raw) => Err(ReadFailure::Os(raw)),
                None => Err(ReadFailure::UnexpectedEof),
            },
        }
    }
}

// The pinned FileExt contract advances one sequence of physical attempts.
// AArch64 GNU and musl probes check the slot, byte offset and replies.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires stable_image(file,image@), offset + old(into).len() <= image@.len(), offset + old(into).len() <= u64::MAX,
    ensures final(into).len() == old(into).len(),
        transfers::recorded(old(log)@,final(log)@,slot(file) as int,|count:usize| count as nat),
        read_receipt(offset as int,old(log)@.0.len(),final(log)@.0,image@,final(into)@,outcome(r)),
))]
pub(crate) fn read_at(
    file: &File,
    offset: u64,
    into: &mut [u8],
    #[cfg(verus_keep_ghost)] image: Ghost<Seq<u8>>,
    #[cfg(verus_keep_ghost)] log: &mut Ghost<Reads>,
) -> io::Result<()> {
    file.read_exact_at(into, offset)
}
