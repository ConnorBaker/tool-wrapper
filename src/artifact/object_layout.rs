//! ELF64 wire coordinates, checked against the pinned layout in tests.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

macro_rules! offsets {
    ($record:ty; $($name:ident = $field:ident @ $at:literal),+ $(,)?) => {
        $(
            #[cfg_attr(verus_keep_ghost, verus_verify)]
            pub const $name: usize = $at;
        )+
        #[cfg(test)]
        const _: () = { $(assert!(std::mem::offset_of!($record, $field) == $name);)+ };
    };
}

offsets!(object::elf::FileHeader64<object::LittleEndian>;
    E_TYPE = e_type @ 16, E_MACHINE = e_machine @ 18,
    E_VERSION = e_version @ 20, E_PHOFF = e_phoff @ 32, E_SHOFF = e_shoff @ 40,
    E_EHSIZE = e_ehsize @ 52, E_PHENTSIZE = e_phentsize @ 54, E_PHNUM = e_phnum @ 56,
    E_SHENTSIZE = e_shentsize @ 58, E_SHNUM = e_shnum @ 60, E_SHSTRNDX = e_shstrndx @ 62,
);
offsets!(object::elf::Ident;
    EI_CLASS = class @ 4, EI_DATA = data @ 5,
    EI_VERSION = version @ 6, EI_OSABI = os_abi @ 7, EI_ABIVERSION = abi_version @ 8,
);
offsets!(object::elf::SectionHeader64<object::LittleEndian>;
    SH_NAME = sh_name @ 0, SH_TYPE = sh_type @ 4, SH_FLAGS = sh_flags @ 8,
    SH_OFFSET = sh_offset @ 24, SH_SIZE = sh_size @ 32, SH_LINK = sh_link @ 40,
    SH_INFO = sh_info @ 44,
);

#[cfg(test)]
const _: () = {
    use object::elf::{ELFCLASS32, ELFCLASS64, ELFDATA2LSB, ELFDATA2MSB, EV_CURRENT};
    assert!(std::mem::offset_of!(object::elf::FileHeader64<object::LittleEndian>, e_ident) == 0);
    assert!(std::mem::offset_of!(object::elf::Ident, magic) == 0);
    assert!(ELFCLASS32.0 == 1 && ELFCLASS64.0 == 2);
    assert!(ELFDATA2LSB.0 == 1 && ELFDATA2MSB.0 == 2);
    assert!(EV_CURRENT.0 == 1);
};

#[cfg_attr(verus_keep_ghost, verus_spec(bytes =>
    requires at + N <= 64,
    ensures bytes@ == record@.subrange(at as int,at + N),
))]
pub(super) fn field<const N: usize>(record: &[u8; 64], at: usize) -> [u8; N] {
    let mut value = [0; N];
    value.copy_from_slice(&record[at..at + N]);
    value
}
