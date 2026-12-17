//! Admit and read an artifact through its borrowed file descriptor.

#[cfg(verus_keep_ghost)]
use crate::{
    elf_exact_read::{Call, read_receipt},
    installed_open::{State, abi, bits, convert, record, slot, stable_slots, well_formed},
    metadata_cache::history::ReadFailure,
    native_artifact::{APPEND, F_GETFL},
    native_commit::{Abi, Call as NativeCall, Reply},
    native_fcntl,
    std_wait::{errno, io_errno},
    transfers,
};
use rustix::{
    fs::{OFlags, fcntl_getfl},
    io as rx,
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

    pub(crate) open spec fn flag_call(abi:Abi, fd:i32) -> NativeCall {
        let request = native_fcntl::call(abi,fd,F_GETFL as i32,0);
        NativeCall::StatusFlags(request.opcode,request.fd,request.command as u32)
    }

    pub(crate) open spec fn appended(reply:Reply) -> Result<bool,i32> {
        match reply {
            Reply::Flags(bits) => Ok(bits & APPEND != 0),
            Reply::Error(code) => Err(code),
            _ => arbitrary(),
        }
    }
}

// Linux Rustix samples F_GETFL once at the borrowed descriptor's slot.
#[inline]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    with -> inspected: Ghost<i32>
    ensures inspected@ == slot(file), r matches Err(e) ==> 1 <= errno(e) <= 4095,
))]
fn get_flags(file: &File) -> rx::Result<OFlags> {
    proof_with! { |= Ghost(slot(file)) }
    fcntl_getfl(file)
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires well_formed(old(state)@),
    ensures stable_slots(old(state)@,final(state)@),
        (final(state)@.0.last().1 is Flags || final(state)@.0.last().1 is Error),
        final(state)@.0 == old(state)@.0.push((flag_call(abi(),slot(file)),final(state)@.0.last().1)),
        r matches Err(e) ==> io_errno(&e) is Some,
        convert(r) == appended(final(state)@.0.last().1),
))]
pub(crate) fn appends(
    file: &File,
    #[cfg(verus_keep_ghost)] state: &mut Tracked<State>,
) -> io::Result<bool> {
    proof_decl! { let ghost inspected: i32; }
    proof_with! { => Ghost(inspected) }
    let flags = get_flags(file);
    proof! {
        let reply = match flags { Ok(flags) => Reply::Flags(bits(flags)), Err(e) => Reply::Error(errno(e)) };
        let slots = state@.1.last();
        record(state.borrow_mut(),flag_call(abi(),inspected),0,reply,slots);
    }
    match flags {
        Ok(flags) => {
            proof! {
                let sampled = bits(flags);
                assert((sampled & APPEND == APPEND) == (sampled & APPEND != 0)) by (bit_vector);
            }
            Ok(flags.contains(OFlags::APPEND))
        }
        Err(error) => Err(error.into()),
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
