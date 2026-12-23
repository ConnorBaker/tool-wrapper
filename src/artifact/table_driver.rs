//! Inspect the file header, optional extended count, section rows and string table.

use super::elf::{Headers, Tables};
use super::{
    object_header,
    object_layout::{self as layout, field},
    object_row,
};
#[cfg(verus_keep_ghost)]
use crate::{
    elf::{TableValues, malformed_elf, values},
    elf_exact_read::Allocator,
    elf_wire_admission::{Image, Trace, read_owned},
    elf_wire_tables as wire,
    native_artifact::{Error, Kernel},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use {
    super::{
        Artifact as Image,
        object_elf::{compressed_names, identification, malformed_elf, unsupported_version},
        read_owned,
    },
    std::io::Error,
};

// Attach the native transfer history to a borrowed metadata window under Verus.
#[cfg(verus_keep_ghost)]
macro_rules! image { () => { Image<'_,'_,K,A> }; }
#[cfg(not(verus_keep_ghost))]
macro_rules! image { () => { Image<'_> }; }

/// ELF header fields that identify an alternate object-file version.
#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Eq, PartialEq))]
pub struct ElfHeaderVersion {
    /// Object type (`e_type`).
    pub file_type: u16,
    /// Target architecture (`e_machine`).
    pub machine: u16,
    /// OS or ABI identifier (`EI_OSABI`).
    pub os_abi: u8,
    /// Revision of that ABI (`EI_ABIVERSION`).
    pub abi_version: u8,
    /// Object-file version (`e_version`).
    pub version: u32,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures !r,))]
pub fn reject_extra_version(_: ElfHeaderVersion) -> bool {
    false
}

verus! {
    fn identification() -> (e:Error) ensures e == Error::Identification { Error::Identification }
    fn unsupported_version() -> (e:Error) ensures e == Error::UnsupportedVersion { Error::UnsupportedVersion }
    fn compressed_names() -> (e:Error) ensures e == Error::CompressedNames { Error::CompressedNames }
}

pub(super) struct Declared {
    pub file_size: u64,
    pub header_size: u64,
    pub section_offset: u64,
    pub section_stride: u16,
    pub name_index: u16,
    pub program_count: u16,
    pub direct_sections: u16,
    pub program_offset: u64,
    pub program_stride: u16,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const PROGRAM_HEADER_SIZE: u64 = 56;

verus! {
pub(super) struct PolicyVisit {
    pub fields: ElfHeaderVersion,
    pub accepted: bool,
    pub before: Seq<Request>,
}
pub(super) type Request = (u64, u64);
pub(super) type Terminal = Option<(Request, Error)>;
pub(super) type Observation<T> = (Result<T, Error>, Seq<Request>);

// The wire law supplies the full ordered plan. A failed physical read
// shortens it at the failed request and keeps that exact error.
pub(super) open spec fn refines<K:Kernel,A:Allocator,T>(
    expected: Observation<T>, actual: Result<T, Error>, state:&Trace<'_,K,A>,
) -> bool {
    let (value,calls) = expected;
    match state.terminal@ {
        None => actual == value && state.calls@ == calls,
        Some((key,error)) => actual == Err(error)
            && state.calls@.len() > 0 && state.calls@.last() == key && state.calls@.is_prefix_of(calls),
    }
}
}

// The window check already established that both endpoints fit this image.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires at + count <= old(*bytes).len(),
    ensures r@ == old(*bytes)@.subrange(at as int,at + count),
))]
pub(super) fn memory<'a>(bytes: &'a &mut [u8], at: u64, count: u64) -> &'a [u8] {
    let part =
        crate::bytes::borrowed::Slice::from_mut_range(bytes, at as usize..(at + count) as usize);
    proof! {
        use crate::bytes::borrowed::{destination, displaced};
        assert(displaced(part.pointer(), destination(old(*bytes)), at as int));
    }
    part.bytes()
}

// Rust's exact partition into fixed-width records preserves their order,
// alignment and addresses. Each call here receives a whole number of rows.
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus_spec(rows =>
    requires bytes.len() % 64 == 0,
    ensures 64 * rows.len() == bytes.len(),
        forall|i:int| 0 <= i < rows.len() ==> (#[trigger] rows@[i])@ == bytes@.subrange(64*i,64*i+64),
))]
pub(super) fn records(bytes: &[u8]) -> &[[u8; 64]] {
    bytes.as_chunks::<64>().0
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires source.active(old(state)), old(state).terminal@ is None,
    ensures source.active(final(state)),
        refines(wire::region(source.snapshot(),at,count,old(state).calls@),
            match r { Ok(slice) => Ok(slice@), Err(e) => Err(e) },final(state)),
        final(state).terminal@ is Some ==> final(state).calls@.len() == old(state).calls@.len()+1,
))]
pub(super) fn window<
    'a,
    #[cfg(verus_keep_ghost)] K: Kernel,
    #[cfg(verus_keep_ghost)] A: Allocator,
>(
    source: &'a image!(),
    at: u64,
    count: u64,
    storage: &'a mut Vec<u8>,
    #[cfg(verus_keep_ghost)] state: &mut Trace<'_, K, A>,
) -> Result<&'a [u8], Error> {
    proof! {
        reveal(crate::artifact_storage::Storage::active);
        reveal(crate::artifact_storage::Storage::snapshot);
    }
    if crate::file_bytes::range_end(at, count, source.size()).is_none() {
        return Err(malformed_elf());
    }
    let slice: &[u8] = match source {
        Image::Bytes(bytes) => {
            proof! { state.calls = Ghost(state.calls@.push((at,count))); }
            memory(bytes, at, count)
        }
        Image::File(_) if count == 0 => {
            proof! {
                state.calls = Ghost(state.calls@.push((at,count)));
                assert(state.calls@.drop_last() =~= old(state).calls@);
                assert(source.snapshot().subrange(at as int,at as int) =~= Seq::<u8>::empty());
            }
            &[]
        }
        Image::File(open) => {
            let bytes = read_owned(
                #[cfg(verus_keep_ghost)]
                state,
                #[cfg(verus_keep_ghost)]
                source,
                #[cfg(not(verus_keep_ghost))]
                open.file,
                at,
                count,
            )?;
            *storage = bytes;
            let part = crate::bytes::borrowed::Slice::from_vec_range(storage, 0..storage.len());
            proof! {
                use crate::bytes::borrowed::{displaced,allocation};
                assert(part@ =~= bytes@);
                assert(displaced(part.pointer(),allocation(&bytes),0));
            }
            part.bytes()
        }
    };
    proof! { assert(slice@ == source.snapshot().subrange(at as int,at+count)); }
    Ok(slice)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires source.active(old(state)), old(state).terminal@ is None,
    ensures source.active(final(state)),
        refines(wire::region(source.snapshot(),at,64,old(state).calls@),
            match r { Ok(row) => Ok(row@), Err(e) => Err(e) },final(state)),
        final(state).terminal@ is Some ==> final(state).calls@.len() == old(state).calls@.len()+1,
))]
fn record<#[cfg(verus_keep_ghost)] K: Kernel, #[cfg(verus_keep_ghost)] A: Allocator>(
    source: &image!(),
    at: u64,
    #[cfg(verus_keep_ghost)] state: &mut Trace<'_, K, A>,
) -> Result<[u8; 64], Error> {
    let mut storage = Vec::new();
    let bytes = window(
        source,
        at,
        64,
        &mut storage,
        #[cfg(verus_keep_ghost)]
        state,
    )?;
    let rows = records(bytes);
    proof! { assert(rows@[0]@ == bytes@.subrange(0,64)); assert(rows@[0]@ =~= bytes@); }
    Ok(rows[0])
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires source.active(old(state)), old(state).terminal@ is None, old(state).calls@ == Seq::empty(),
        old(visit)@ is None, wire::callable(policy),
    ensures source.active(final(state)),
        r matches Ok(t) ==> t.headers.valid() && t.headers.size == source.snapshot().len(),
        refines(wire::admission(source.snapshot(),wire::accepted(final(visit)@)).0, values(r),final(state)),
        final(visit)@ == wire::visit(source.snapshot(),wire::accepted(final(visit)@),final(state).calls@,final(state).terminal@),
        wire::answered(policy,final(visit)@),
))]
pub(super) fn admit<
    'a,
    #[cfg(verus_keep_ghost)] K: Kernel,
    #[cfg(verus_keep_ghost)] A: Allocator,
>(
    source: &'a image!(),
    policy: impl FnOnce(ElfHeaderVersion) -> bool,
    rows: &'a mut Vec<u8>,
    names: &'a mut Vec<u8>,
    #[cfg(verus_keep_ghost)] state: &mut Trace<'_, K, A>,
    #[cfg(verus_keep_ghost)] visit: &mut Ghost<Option<PolicyVisit>>,
) -> Result<Tables<'a>, Error> {
    proof! { assert(source.extent() == source.snapshot().len()) by { reveal(crate::artifact_storage::Storage::active); } }
    let raw = record(
        source,
        0,
        #[cfg(verus_keep_ghost)]
        state,
    )?;
    let Some((header, version)) = object_header::parse(&raw, source.size()) else {
        return Err(identification());
    };
    if version.version == 0 {
        return Err(malformed_elf());
    }
    if version.version != 1 {
        let accepted = policy(version);
        proof! { *visit = Ghost(Some(PolicyVisit { fields:version, accepted, before: state.calls@ })); }
        if !accepted {
            return Err(unsupported_version());
        }
    }
    tables(
        source,
        header,
        rows,
        names,
        #[cfg(verus_keep_ghost)]
        state,
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires source.active(old(state)), old(state).terminal@ is None, header.file_size == source.snapshot().len(),
    ensures source.active(final(state)),
        r matches Ok(t) ==> t.headers.valid() && t.headers.size == header.file_size,
        refines(wire::inspection(source.snapshot(),header,old(state).calls@), values(r),final(state)),
        final(state).terminal@ is Some ==> final(state).calls@.len() > old(state).calls@.len(),
))]
fn tables<'a, #[cfg(verus_keep_ghost)] K: Kernel, #[cfg(verus_keep_ghost)] A: Allocator>(
    source: &'a image!(),
    header: Declared,
    row_storage: &'a mut Vec<u8>,
    name_storage: &'a mut Vec<u8>,
    #[cfg(verus_keep_ghost)] state: &mut Trace<'_, K, A>,
) -> Result<Tables<'a>, Error> {
    let at = header.section_offset;
    if header.header_size < 64
        || at == 0
        || header.section_stride != 64
        || header.direct_sections >= 0xff00
    {
        return Err(malformed_elf());
    }
    let count = if header.direct_sections == 0 {
        let zero = record(
            source,
            at,
            #[cfg(verus_keep_ghost)]
            state,
        )?;
        u64::from_le_bytes(field(&zero, layout::SH_SIZE))
    } else {
        u64::from(header.direct_sections)
    };
    if count == 0 || count > u64::from(u32::MAX) {
        return Err(malformed_elf());
    }
    let bytes = window(
        source,
        at,
        count * 64,
        row_storage,
        #[cfg(verus_keep_ghost)]
        state,
    )?;
    let rows = records(bytes);
    proof! {
        let rs = wire::rows(source.snapshot(),at,count);
        assert forall|i:int| 0 <= i < rows.len() implies (#[trigger] rows@[i])@ == rs[i] by {
            assert(rows@[i]@ == bytes@.subrange(64*i,64*i+64));
            assert(bytes@.subrange(64*i,64*i+64) =~= rs[i]);
        }
        assert(rows@.map_values(|row:[u8;64]| row@) =~= rs);
    }
    let zero = &rows[0];
    if object_row::kind(zero).kind != 0 {
        return Err(malformed_elf());
    }
    let index = match header.name_index {
        0xffff => u32::from_le_bytes(field(zero, layout::SH_LINK)) as usize,
        n if n < 0xff00 => n as usize,
        _ => return Err(malformed_elf()),
    };
    if index == 0 || index >= rows.len() {
        return Err(malformed_elf());
    }
    let row = &rows[index];
    let kind = object_row::kind(row);
    if kind.kind != 3 {
        return Err(malformed_elf());
    }
    if kind.compressed {
        return Err(compressed_names());
    }
    let (start, len) = object_row::extent(row);
    let names = window(
        source,
        start,
        len,
        name_storage,
        #[cfg(verus_keep_ghost)]
        state,
    )?;
    if !names.is_empty() && (names[0] != 0 || names[names.len() - 1] != 0) {
        return Err(malformed_elf());
    }
    let programs = match header.program_count {
        0xffff => u32::from_le_bytes(field(zero, layout::SH_INFO)),
        n => u32::from(n),
    };
    let Some(headers) = table_headers(header, count, programs) else {
        return Err(malformed_elf());
    };
    Ok(Tables {
        headers,
        rows,
        names,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires h.section_offset + 64 * rows <= h.file_size,
    ensures r == wire::spans(h,rows,programs),
        r matches Some(t) ==> t.valid() && t.size == h.file_size,
))]
pub(super) fn table_headers(h: Declared, rows: u64, programs: u32) -> Option<Headers> {
    let program_size = PROGRAM_HEADER_SIZE * programs as u64;
    if (h.program_offset == 0) != (programs == 0)
        || programs != 0 && h.program_stride as u64 != PROGRAM_HEADER_SIZE
        || h.program_offset > h.file_size
        || program_size > h.file_size - h.program_offset
        || h.header_size > h.file_size
    {
        None
    } else {
        Some(Headers {
            size: h.file_size,
            header_size: h.header_size,
            section_headers: h.section_offset..h.section_offset + 64 * rows,
            program_headers: h.program_offset..h.program_offset + program_size,
        })
    }
}
