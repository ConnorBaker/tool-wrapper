//! Interpret the section-row observations returned by the pinned object reader.

#[cfg(verus_keep_ghost)]
use crate::{elf_wire_rows, object_contracts};
use object::LittleEndian;
use object::elf::SectionHeader64;
use object::read::{StringTable, elf::SectionHeader};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) type Header = SectionHeader64<LittleEndian>;

#[cfg_attr(verus_keep_ghost, verus::trusted)]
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

const NULL: u32 = 0;
const COMPRESSED: u64 = 0x800;

#[cfg(not(verus_keep_ghost))]
const _: () = {
    assert!(NULL == object::elf::SHT_NULL.0);
    assert!(COMPRESSED == object::elf::SHF_COMPRESSED.0);
};

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == elf_wire_rows::row_kind(object_contracts::row_bytes(row)),))]
pub(super) fn kind(row: &Header) -> RowKind {
    proof! { object_contracts::little_endian_row(row); }
    RowKind {
        kind: row.sh_type(LittleEndian).0,
        compressed: row.sh_flags(LittleEndian).0 & COMPRESSED != 0,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == elf_wire_rows::file_range(object_contracts::row_bytes(row)),))]
pub(super) fn range(row: &Header) -> Option<(u64, u64)> {
    proof! { object_contracts::little_endian_row(row); }
    row.file_range(LittleEndian)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures elf_wire_rows::observation(object_contracts::row_bytes(row), names@) == match r {
        Ok(Some(entry)) => Ok(Some((entry.name@,entry.range,entry.compressed))),
        Ok(None) => Ok(None),
        Err(()) => Err(()),
    },
))]
pub(super) fn observe<'a>(row: &Header, names: &'a [u8]) -> Result<Option<Observed<'a>>, ()> {
    proof! { object_contracts::little_endian_row(row); }
    if row.sh_type(LittleEndian).0 == NULL {
        return Ok(None);
    }
    let index = row.sh_name(LittleEndian);
    let name = if names.is_empty() && index == 0 {
        proof! { assert(names@ =~= Seq::<u8>::empty()); }
        names
    } else {
        StringTable::<&[u8]>::new(names).get(index)?
    };
    Ok(Some(Observed {
        name,
        range: range(row),
        compressed: row.sh_flags(LittleEndian).0 & COMPRESSED != 0,
    }))
}
