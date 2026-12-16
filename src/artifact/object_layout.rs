//! Wire coordinates for the object reader's ELF64 records.

macro_rules! fields {
    ($apply:ident, $header:ty, $ident:ty, $section:ty) => {
        $apply!($header,
            e_ident: 0, e_type: 16, e_machine: 18, e_version: 20, e_phoff: 32, e_shoff: 40,
            e_ehsize: 52, e_phentsize: 54, e_phnum: 56, e_shentsize: 58, e_shnum: 60, e_shstrndx: 62,
        );
        $apply!($ident,
            magic: 0, class: 4, data: 5, version: 6, os_abi: 7, abi_version: 8,
        );
        $apply!($section,
            sh_name: 0, sh_type: 4, sh_flags: 8, sh_offset: 24, sh_size: 32, sh_link: 40, sh_info: 44,
        );
    };
}

macro_rules! identification {
    ($apply:ident) => {
        $apply!(
            ELFCLASS32 = 1,
            ELFCLASS64 = 2,
            ELFDATA2LSB = 1,
            ELFDATA2MSB = 2,
            EV_CURRENT = 1
        );
    };
}

pub(super) use {fields, identification};
