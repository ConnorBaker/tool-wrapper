//! Decode bounded, positioned metadata with the pinned object reader.

use super::table_driver::{self, Identified, Rejection};
use super::{Artifact, ElfHeaderVersion, elf, malformed_elf, metadata_cache};
use crate::file_bytes::{read_until, within};
use object::LittleEndian;
use object::elf::{self as abi, FileHeader64, ProgramHeader64, SectionHeader64};
use object::read::elf::{FileHeader, SectionHeader};
use object::read::{ReadRef, StringTable};
use std::cell::{Cell, OnceCell};
use std::io;
use std::ops::Range;

#[cfg(kani)]
#[path = "../../proof/object_elf.rs"]
mod kani_proofs;

// These object APIs request at most the file header, section zero, the complete
// section/program header tables and the section-name table. Returning a slice
// already stored in a cell lets object borrow it through later reads.
#[derive(Default)]
pub(super) struct Cache {
    blocks: [OnceCell<(u64, Vec<u8>)>; metadata_cache::SLOTS],
    read_error: Cell<Option<io::Error>>,
}

#[derive(Clone, Copy)]
struct Metadata<'a, 'file> {
    file: &'a Artifact<'file>,
    cache: &'a Cache,
}

impl Cache {
    fn result<T>(&self, parsed: object::read::Result<T>) -> io::Result<T> {
        self.finish(parsed, malformed_elf)
    }

    fn finish<T>(
        &self,
        parsed: object::read::Result<T>,
        format_error: impl FnOnce() -> io::Error,
    ) -> io::Result<T> {
        metadata_cache::finish(self.read_error.take(), parsed, format_error)
    }

    fn with_pending<T>(&self, read: impl FnOnce(&mut Option<io::Error>) -> T) -> T {
        let mut pending = self.read_error.take();
        let result = read(&mut pending);
        self.read_error.set(pending);
        result
    }

    #[cfg(kani)]
    fn read(
        &self,
        offset: u64,
        count: u64,
        read: impl FnOnce(u64, u64) -> io::Result<Vec<u8>>,
    ) -> Result<&[u8], ()> {
        self.with_pending(|error| {
            metadata_cache::file_at(&self.blocks, offset, count, error, &mut (), |_, p, n| {
                read(p, n)
            })
            .map(metadata_cache::Slice::bytes)
        })
    }
}

impl<'a> Metadata<'a, '_> {
    fn file_bytes_at(mut self, offset: u64, count: u64) -> Result<&'a [u8], ()> {
        self.cache.with_pending(|error| {
            metadata_cache::bytes_at(
                self.file.size(),
                offset,
                count,
                &self.cache.blocks,
                error,
                &mut self.file,
                |file, at, len| file.read(at, len),
            )
            .map(metadata_cache::Slice::bytes)
        })
    }
}

impl<'a> ReadRef<'a> for Metadata<'a, '_> {
    fn len(self) -> Result<u64, ()> {
        Ok(self.file.size())
    }

    fn read_bytes_at(self, offset: u64, count: u64) -> Result<&'a [u8], ()> {
        match self.file {
            Artifact::Bytes(bytes) => within(bytes, 0, offset, count).ok_or(()),
            Artifact::File(_) => self.file_bytes_at(offset, count),
        }
    }

    fn read_bytes_at_until(self, range: Range<u64>, delimiter: u8) -> Result<&'a [u8], ()> {
        let len = range.end.checked_sub(range.start).ok_or(())?;
        read_until(self.read_bytes_at(range.start, len)?, 0, len, delimiter).ok_or(())
    }
}

#[derive(Clone, Copy)]
struct NameBytes<'a>(&'a [u8]);

impl<'a> ReadRef<'a> for NameBytes<'a> {
    fn len(self) -> Result<u64, ()> {
        Ok(self.0.len() as u64)
    }

    fn read_bytes_at(self, offset: u64, count: u64) -> Result<&'a [u8], ()> {
        self.0.read_bytes_at(offset, count)
    }

    fn read_bytes_at_until(self, range: Range<u64>, delimiter: u8) -> Result<&'a [u8], ()> {
        read_until(self.0, range.start, range.end, delimiter).ok_or(())
    }
}

impl ElfHeaderVersion {
    fn from_header(header: &FileHeader64<LittleEndian>) -> Self {
        Self {
            file_type: header.e_type(LittleEndian).0,
            machine: header.e_machine(LittleEndian).0,
            os_abi: header.e_ident().os_abi.0,
            abi_version: header.e_ident().abi_version,
            version: header.e_version(LittleEndian),
        }
    }
}

type Header = FileHeader64<LittleEndian>;

macro_rules! field_layout {
    ($record:ty, $($field:ident: $at:literal,)+) => {
        $(assert!(std::mem::offset_of!($record, $field) == $at);)+
    };
}

// The positioned-read contracts use these exact widths at any file offset.
const _: () = {
    assert!(size_of::<Header>() == 64 && align_of::<Header>() == 1);
    assert!(size_of::<SectionHeader64<LittleEndian>>() == 64);
    assert!(align_of::<SectionHeader64<LittleEndian>>() == 1);
    assert!(size_of::<ProgramHeader64<LittleEndian>>() == 56);
    assert!(align_of::<ProgramHeader64<LittleEndian>>() == 1);
    field_layout!(Header,
        e_ident: 0, e_type: 16, e_machine: 18, e_version: 20, e_phoff: 32, e_shoff: 40,
        e_ehsize: 52, e_phentsize: 54, e_phnum: 56, e_shentsize: 58, e_shnum: 60, e_shstrndx: 62,
    );
    field_layout!(abi::Ident,
        magic: 0, class: 4, data: 5, version: 6, os_abi: 7, abi_version: 8,
    );
    field_layout!(SectionHeader64<LittleEndian>,
        sh_name: 0, sh_type: 4, sh_flags: 8, sh_offset: 24, sh_size: 32, sh_link: 40, sh_info: 44,
    );
};

struct Decoded<'a, 'file> {
    header: &'a Header,
    data: Metadata<'a, 'file>,
}

struct Initial<'a, 'file> {
    data: Metadata<'a, 'file>,
    policy: fn(ElfHeaderVersion) -> bool,
}

impl<'a, 'file> table_driver::Start<'a> for Initial<'a, 'file> {
    type Error = io::Error;
    type Observed = Decoded<'a, 'file>;

    fn length(&self) -> u64 {
        self.data.file.size()
    }

    fn header(&self) -> io::Result<Identified<Self::Observed>> {
        let unsupported = || io::Error::other("the output isn't a 64-bit little-endian ELF file");
        let header = self
            .data
            .cache
            .finish(Header::parse(self.data), unsupported)?;
        let endian = header.endian().map_err(|_| unsupported())?;
        Ok(Identified {
            source: Decoded {
                header,
                data: self.data,
            },
            declared: table_driver::Declared {
                file_size: self.length(),
                header_size: u64::from(header.e_ehsize(endian)),
                section_offset: header.e_shoff(endian),
                direct_sections: header.e_shnum(endian),
                program_offset: header.e_phoff(endian),
            },
            version: ElfHeaderVersion::from_header(header),
        })
    }

    fn allows(self, fields: ElfHeaderVersion) -> bool {
        (self.policy)(fields)
    }

    fn reject(fault: Rejection) -> io::Error {
        match fault {
            Rejection::Malformed => malformed_elf(),
            Rejection::UnsupportedVersion => io::Error::new(
                io::ErrorKind::Unsupported,
                "unsupported ELF object-file version",
            ),
        }
    }
}

impl<'a> table_driver::Source<'a> for Decoded<'a, '_> {
    type Error = io::Error;
    type Raw = SectionHeader64<LittleEndian>;

    fn sections(&self) -> io::Result<&'a [Self::Raw]> {
        self.data
            .cache
            .result(self.header.section_headers(LittleEndian, self.data))
    }

    fn name_index(&self) -> io::Result<usize> {
        self.data
            .cache
            .result(self.header.section_strings_index(LittleEndian, self.data))
            .map(|index| index.0)
    }

    fn kind(&self, row: &Self::Raw) -> table_driver::RowKind {
        table_driver::RowKind {
            kind: row.sh_type(LittleEndian).0,
            compressed: row.sh_flags(LittleEndian).contains(abi::SHF_COMPRESSED),
        }
    }

    fn strings(&self, row: &Self::Raw) -> io::Result<&'a [u8]> {
        self.data.cache.result(row.data(LittleEndian, self.data))
    }

    fn program_count(&self) -> io::Result<u32> {
        let header = self.header;
        let data = self.data;
        if header.e_phoff(LittleEndian) == 0 {
            data.cache.result(header.phnum(LittleEndian, data))
        } else {
            let rows = data
                .cache
                .result(header.program_headers(LittleEndian, data))?;
            u32::try_from(rows.len()).map_err(|_| malformed_elf())
        }
    }

    fn malformed(&self) -> io::Error {
        malformed_elf()
    }

    fn compressed_names(&self) -> io::Error {
        io::Error::new(
            io::ErrorKind::Unsupported,
            "cannot read compressed ELF section names",
        )
    }
}

pub(super) fn tables<'a>(
    file: &'a Artifact<'_>,
    cache: &'a Cache,
    accept_additional_version: fn(ElfHeaderVersion) -> bool,
) -> io::Result<elf::Tables<'a, SectionHeader64<LittleEndian>>> {
    table_driver::admit(Initial {
        data: Metadata { file, cache },
        policy: accept_additional_version,
    })
}

impl elf::ObjectRow for SectionHeader64<LittleEndian> {
    fn read<'a>(&self, names: &'a [u8]) -> Result<Option<elf::Row<'a>>, ()> {
        elf::read_row!(self, names)
    }
}
