//! Inspect the file header, optional extended count, section rows and string table.

use super::elf::{Headers, Tables};
use super::{
    object_header,
    object_layout::{self as layout, field},
    object_row,
};
#[cfg(verus_keep_ghost)]
use crate::{
    elf::{TableValues, values},
    elf_exact_read::Error as ReadFailure,
    elf_wire_tables as wire,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
pub(super) fn reject_extra_version(_: ElfHeaderVersion) -> bool {
    false
}

pub(super) enum Rejection {
    Identification,
    Malformed,
    UnsupportedVersion,
    CompressedNames,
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
pub(super) type Terminal = Option<(Request, ReadFailure)>;
pub(super) type Observation<T, E> = (Result<T, E>, Seq<Request>);

pub(super) trait Trace {
    spec fn calls(&self) -> Seq<Request>;
    spec fn terminal(&self) -> Terminal;
}

// The wire law supplies the full ordered plan. A failed physical read
// shortens it at the failed request and keeps that exact error.
pub(super) open spec fn refines<S:Source,T>(
    expected: Observation<T, S::Error>, actual: Result<T, S::Error>, state:&S::State,
) -> bool {
    let (value,calls) = expected;
    match state.terminal() {
        None => actual == value && state.calls() == calls,
        Some((key,error)) => actual == Err(S::io_error(error))
            && state.calls().len() > 0 && state.calls().last() == key && state.calls().is_prefix_of(calls),
    }
}
}

proof_trait! {
    trait Source {
        spec {
            type State: Trace;
            spec fn active(&self, state: &Self::State) -> bool;
            spec fn snapshot(&self) -> Seq<u8>;
            spec fn diagnostic(fault:Rejection) -> Self::Error;
            spec fn io_error(error:ReadFailure) -> Self::Error;
        }
        type Error;
        fn length(&self) -> (n: u64) { ensures forall|s:&Self::State| #[trigger] self.active(s) ==> n == self.snapshot().len(), }
        fn reject(fault: Rejection) -> (r: Self::Error) { ensures r == Self::diagnostic(fault), }
        fn read<'a>(&'a self, at:u64,count:u64,storage:&'a mut Vec<u8>,
            #[cfg(verus_keep_ghost)] state: &mut Self::State) -> (r: Result<&'a [u8], Self::Error>) {
            requires self.active(old(state)), old(state).terminal() is None,
                at + count <= self.snapshot().len(),
            ensures self.active(final(state)), final(state).calls() == old(state).calls().push((at,count)),
                match r {
                    Ok(slice) => final(state).terminal() is None && slice@ == self.snapshot().subrange(at as int,at+count),
                    Err(e) => count > 0 && (final(state).terminal() matches Some((key,error))
                        && key == (at,count) && e == Self::io_error(error)),
                },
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
    requires source.active(old(state)), old(state).terminal() is None,
    ensures source.active(final(state)),
        refines::<S,_>(wire::region::<S>(source.snapshot(),at,count,old(state).calls()),
            match r { Ok(slice) => Ok(slice@), Err(e) => Err(e) },final(state)),
        final(state).terminal() is Some ==> final(state).calls().len() == old(state).calls().len()+1,
))]
pub(super) fn window<'a, S: Source>(
    source: &'a S,
    at: u64,
    count: u64,
    storage: &'a mut Vec<u8>,
    #[cfg(verus_keep_ghost)] state: &mut S::State,
) -> Result<&'a [u8], S::Error> {
    if crate::file_bytes::range_end(at, count, source.length()).is_none() {
        return Err(S::reject(Rejection::Malformed));
    }
    source.read(
        at,
        count,
        storage,
        #[cfg(verus_keep_ghost)]
        state,
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires source.active(old(state)), old(state).terminal() is None,
    ensures source.active(final(state)),
        refines::<S,_>(wire::region::<S>(source.snapshot(),at,64,old(state).calls()),
            match r { Ok(row) => Ok(row@), Err(e) => Err(e) },final(state)),
        final(state).terminal() is Some ==> final(state).calls().len() == old(state).calls().len()+1,
))]
fn record<S: Source>(
    source: &S,
    at: u64,
    #[cfg(verus_keep_ghost)] state: &mut S::State,
) -> Result<[u8; 64], S::Error> {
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
    requires source.active(old(state)), old(state).terminal() is None, old(state).calls() == Seq::empty(),
        old(visit)@ is None, wire::callable(policy),
    ensures source.active(final(state)),
        r matches Ok(t) ==> t.headers.valid() && t.headers.size == source.snapshot().len(),
        refines::<S,_>(wire::admission::<S>(source.snapshot(),wire::accepted(final(visit)@)).0, values(r),final(state)),
        final(visit)@ == wire::visit::<S>(source.snapshot(),wire::accepted(final(visit)@),final(state)),
        wire::answered(policy,final(visit)@),
))]
pub(super) fn admit<'a, S: Source>(
    source: &'a S,
    policy: impl FnOnce(ElfHeaderVersion) -> bool,
    rows: &'a mut Vec<u8>,
    names: &'a mut Vec<u8>,
    #[cfg(verus_keep_ghost)] state: &mut S::State,
    #[cfg(verus_keep_ghost)] visit: &mut Ghost<Option<PolicyVisit>>,
) -> Result<Tables<'a>, S::Error> {
    let raw = record(
        source,
        0,
        #[cfg(verus_keep_ghost)]
        state,
    )?;
    let Some((header, version)) = object_header::parse(&raw, source.length()) else {
        return Err(S::reject(Rejection::Identification));
    };
    if version.version == 0 {
        return Err(S::reject(Rejection::Malformed));
    }
    if version.version != 1 {
        let accepted = policy(version);
        proof! { *visit = Ghost(Some(PolicyVisit { fields:version, accepted, before: state.calls() })); }
        if !accepted {
            return Err(S::reject(Rejection::UnsupportedVersion));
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
    requires source.active(old(state)), old(state).terminal() is None, header.file_size == source.snapshot().len(),
    ensures source.active(final(state)),
        r matches Ok(t) ==> t.headers.valid() && t.headers.size == header.file_size,
        refines::<S,_>(wire::inspection::<S>(source.snapshot(),header,old(state).calls()), values(r),final(state)),
        final(state).terminal() is Some ==> final(state).calls().len() > old(state).calls().len(),
))]
fn tables<'a, S: Source>(
    source: &'a S,
    header: Declared,
    row_storage: &'a mut Vec<u8>,
    name_storage: &'a mut Vec<u8>,
    #[cfg(verus_keep_ghost)] state: &mut S::State,
) -> Result<Tables<'a>, S::Error> {
    let at = header.section_offset;
    if header.header_size < 64
        || at == 0
        || header.section_stride != 64
        || header.direct_sections >= 0xff00
    {
        return Err(S::reject(Rejection::Malformed));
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
        return Err(S::reject(Rejection::Malformed));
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
        return Err(S::reject(Rejection::Malformed));
    }
    let index = match header.name_index {
        0xffff => u32::from_le_bytes(field(zero, layout::SH_LINK)) as usize,
        n if n < 0xff00 => n as usize,
        _ => return Err(S::reject(Rejection::Malformed)),
    };
    if index == 0 || index >= rows.len() {
        return Err(S::reject(Rejection::Malformed));
    }
    let row = &rows[index];
    let kind = object_row::kind(row);
    if kind.kind != 3 {
        return Err(S::reject(Rejection::Malformed));
    }
    if kind.compressed {
        return Err(S::reject(Rejection::CompressedNames));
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
        return Err(S::reject(Rejection::Malformed));
    }
    let programs = match header.program_count {
        0xffff => u32::from_le_bytes(field(zero, layout::SH_INFO)),
        n => u32::from(n),
    };
    let Some(headers) = table_headers(header, count, programs) else {
        return Err(S::reject(Rejection::Malformed));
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
