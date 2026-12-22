//! Interpret one physical ELF64 section row and its name.

use super::object_layout::{self as layout, field};
#[cfg(verus_keep_ghost)]
use crate::elf_wire_rows;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) type Header = [u8; 64];

pub struct RowKind {
    pub kind: u32,
    pub compressed: bool,
}

/// A non-null row interpreted in the admitted string table.
pub(super) struct Observed<'a> {
    pub name: &'a [u8],
    pub range: Option<(u64, u64)>,
    pub compressed: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == elf_wire_rows::row_kind(row@),))]
pub(super) fn kind(row: &Header) -> RowKind {
    RowKind {
        kind: u32::from_le_bytes(field(row, layout::SH_TYPE)),
        compressed: u64::from_le_bytes(field(row, layout::SH_FLAGS)) & 0x800 != 0,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires elf_wire_rows::row_kind(row@).kind != 8,
    ensures Some(r) == elf_wire_rows::file_range(row@),
))]
pub(super) fn extent(row: &Header) -> (u64, u64) {
    (
        u64::from_le_bytes(field(row, layout::SH_OFFSET)),
        u64::from_le_bytes(field(row, layout::SH_SIZE)),
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures elf_wire_rows::observation(row@, names@) == match r {
        Ok(Some(entry)) => Ok(Some((entry.name@,entry.range,entry.compressed))),
        Ok(None) => Ok(None),
        Err(()) => Err(()),
    },
))]
pub(super) fn observe<'a>(row: &Header, names: &'a [u8]) -> Result<Option<Observed<'a>>, ()> {
    let flags = kind(row);
    if flags.kind == 0 {
        return Ok(None);
    }
    let index = u32::from_le_bytes(field(row, layout::SH_NAME)) as usize;
    let name = if names.is_empty() && index == 0 {
        proof! { assert(names@ =~= Seq::<u8>::empty()); }
        names
    } else {
        let suffix = names.get(index..).ok_or(())?;
        let end = crate::bytes::first(suffix, 0);
        proof! { suffix@.index_of_first_ensures(0); }
        if end == suffix.len() {
            return Err(());
        }
        &suffix[..end]
    };
    Ok(Some(Observed {
        name,
        range: if flags.kind == 8 {
            None
        } else {
            Some(extent(row))
        },
        compressed: flags.compressed,
    }))
}
