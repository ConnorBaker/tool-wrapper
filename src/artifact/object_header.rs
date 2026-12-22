//! Interpret the identification and fixed fields of a little-endian ELF64 header.

use super::object_layout::{self as layout, field};
use super::table_driver::{Declared, ElfHeaderVersion};
#[cfg(verus_keep_ghost)]
use crate::elf_wire_rows::wire_value;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub(super) open spec fn admitted(raw:Seq<u8>) -> bool {
    &&& raw.len() >= 64
    &&& raw.subrange(0,4) == b"\x7fELF"@
    &&& raw[4] == 2 && raw[5] == 1 && raw[6] == 1
}

pub(super) open spec fn declaration(raw: Seq<u8>, size: u64) -> Declared {
    Declared {
        file_size: size,
        header_size: wire_value!(raw,layout::E_EHSIZE,u16) as u64,
        section_offset: wire_value!(raw,layout::E_SHOFF,u64),
        section_stride: wire_value!(raw,layout::E_SHENTSIZE,u16),
        name_index: wire_value!(raw,layout::E_SHSTRNDX,u16),
        program_count: wire_value!(raw,layout::E_PHNUM,u16),
        direct_sections: wire_value!(raw,layout::E_SHNUM,u16),
        program_offset: wire_value!(raw,layout::E_PHOFF,u64),
        program_stride: wire_value!(raw,layout::E_PHENTSIZE,u16),
    }
}

pub(super) open spec fn revision(raw: Seq<u8>) -> ElfHeaderVersion {
    ElfHeaderVersion {
        file_type: wire_value!(raw,layout::E_TYPE,u16),
        machine: wire_value!(raw,layout::E_MACHINE,u16),
        os_abi: raw[layout::EI_OSABI as int],
        abi_version: raw[layout::EI_ABIVERSION as int],
        version: wire_value!(raw,layout::E_VERSION,u32),
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.is_some() == admitted(raw@),
    r matches Some((d,v)) ==> d == declaration(raw@,size) && v == revision(raw@),
))]
pub(super) fn parse(raw: &[u8; 64], size: u64) -> Option<(Declared, ElfHeaderVersion)> {
    if !crate::bytes::equal(&raw[..4], b"\x7fELF")
        || raw[layout::EI_CLASS] != 2
        || raw[layout::EI_DATA] != 1
        || raw[layout::EI_VERSION] != 1
    {
        return None;
    }
    Some((
        Declared {
            file_size: size,
            header_size: u64::from(u16::from_le_bytes(field(raw, layout::E_EHSIZE))),
            section_offset: u64::from_le_bytes(field(raw, layout::E_SHOFF)),
            section_stride: u16::from_le_bytes(field(raw, layout::E_SHENTSIZE)),
            direct_sections: u16::from_le_bytes(field(raw, layout::E_SHNUM)),
            name_index: u16::from_le_bytes(field(raw, layout::E_SHSTRNDX)),
            program_offset: u64::from_le_bytes(field(raw, layout::E_PHOFF)),
            program_stride: u16::from_le_bytes(field(raw, layout::E_PHENTSIZE)),
            program_count: u16::from_le_bytes(field(raw, layout::E_PHNUM)),
        },
        ElfHeaderVersion {
            file_type: u16::from_le_bytes(field(raw, layout::E_TYPE)),
            machine: u16::from_le_bytes(field(raw, layout::E_MACHINE)),
            os_abi: raw[layout::EI_OSABI],
            abi_version: raw[layout::EI_ABIVERSION],
            version: u32::from_le_bytes(field(raw, layout::E_VERSION)),
        },
    ))
}
