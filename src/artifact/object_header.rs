//! Decode the checked one-window borrow with the pinned ELF header reader.

use super::table_driver::{Declared, ElfHeaderVersion};
#[cfg(verus_keep_ghost)]
use crate::{
    elf_wire_rows::wire_value,
    object_header_contract::{admitted, borrowed_header, header_bytes, little_header},
    object_layout as layout,
};
use object::{LittleEndian, elf::FileHeader64, read::elf::FileHeader};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) type Header = FileHeader64<LittleEndian>;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures (r is Ok) == admitted(bytes@),
        little_header::<Header>(),
        r matches Ok(header) ==> header_bytes(header) == bytes@.take(64),
))]
pub(super) fn parse(bytes: &[u8]) -> Result<&Header, ()> {
    proof! { borrowed_header(bytes); }
    let Ok(header) = Header::parse(bytes) else {
        return Err(());
    };
    let Ok(_) = header.endian() else {
        return Err(());
    };
    proof! {
        let at = layout::EI_DATA as int;
        assert(bytes@.take(64)[at] == bytes@[at]);
    }
    Ok(header)
}

verus! {
pub(super) open spec fn declaration(raw: Seq<u8>, size: u64) -> Declared {
    Declared {
        file_size: size,
        header_size: wire_value!(raw,layout::E_EHSIZE,u16) as u64,
        section_offset: wire_value!(raw,layout::E_SHOFF,u64),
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

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires little_header::<Header>(),
    ensures r.0 == declaration(header_bytes(header),size), r.1 == revision(header_bytes(header)),
))]
pub(super) fn fields(header: &Header, size: u64) -> (Declared, ElfHeaderVersion) {
    let endian = LittleEndian;
    let ident = header.e_ident();
    (
        Declared {
            file_size: size,
            header_size: u64::from(header.e_ehsize(endian)),
            section_offset: header.e_shoff(endian),
            direct_sections: header.e_shnum(endian),
            program_offset: header.e_phoff(endian),
            program_stride: header.e_phentsize(endian),
        },
        ElfHeaderVersion {
            file_type: header.e_type(endian).0,
            machine: header.e_machine(endian).0,
            os_abi: ident.os_abi.0,
            abi_version: ident.abi_version,
            version: header.e_version(endian),
        },
    )
}
