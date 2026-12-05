//! Decode bounded, positioned metadata with the pinned object reader.

use super::{Artifact, ElfHeaderVersion, elf, malformed_elf, metadata_cache, table_driver};
use crate::file_bytes::read_until;
use object::LittleEndian;
use object::elf::{self as abi, FileHeader64, SectionHeader64};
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
    blocks: [OnceCell<(u64, Vec<u8>)>; 5],
    read_error: Cell<Option<io::Error>>,
}

#[derive(Clone, Copy)]
struct Metadata<'a, 'file> {
    file: &'a Artifact<'file>,
    cache: &'a Cache,
}

impl Cache {
    fn result<T>(&self, parsed: object::read::Result<T>) -> io::Result<T> {
        parsed.map_err(|_| self.read_error.take().unwrap_or_else(malformed_elf))
    }

    fn read(
        &self,
        offset: u64,
        count: u64,
        read: impl FnOnce(u64, u64) -> io::Result<Vec<u8>>,
    ) -> Result<&[u8], ()> {
        metadata_cache::read(&self.blocks, offset, count, read).map_err(|error| {
            if let Some(error) = error {
                self.read_error.set(Some(error));
            }
        })
    }
}

impl<'a> ReadRef<'a> for Metadata<'a, '_> {
    fn len(self) -> Result<u64, ()> {
        Ok(self.file.size())
    }

    fn read_bytes_at(self, offset: u64, count: u64) -> Result<&'a [u8], ()> {
        let image = match self.file {
            Artifact::Bytes(bytes) => Some(&bytes[..]),
            Artifact::File(_) => None,
        };
        metadata_cache::bytes_at(self.file.size(), image, offset, count, |at, len| {
            self.cache.read(at, len, |at, len| self.file.read(at, len))
        })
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

    fn check(self, accept_additional_version: fn(Self) -> bool) -> io::Result<()> {
        if self.version == u32::from(abi::EV_NONE.0) {
            return Err(malformed_elf());
        }
        if self.version != u32::from(abi::EV_CURRENT.0) && !accept_additional_version(self) {
            return Err(io::Error::new(
                io::ErrorKind::Unsupported,
                "unsupported ELF object-file version",
            ));
        }
        Ok(())
    }
}

type Header = FileHeader64<LittleEndian>;

struct Decoded<'a, 'file> {
    header: &'a Header,
    data: Metadata<'a, 'file>,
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
        self.data
            .cache
            .result(self.header.phnum(LittleEndian, self.data))
    }

    fn programs(&self) -> io::Result<u64> {
        self.data
            .cache
            .result(self.header.program_headers(LittleEndian, self.data))
            .map(|rows| size_of_val(rows) as u64)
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
    let data = Metadata { file, cache };
    if file.size() < size_of::<Header>() as u64 {
        return Err(malformed_elf());
    }
    let unsupported = || io::Error::other("the output isn't a 64-bit little-endian ELF file");
    let header =
        Header::parse(data).map_err(|_| cache.read_error.take().unwrap_or_else(unsupported))?;
    let endian = header.endian().map_err(|_| unsupported())?;
    ElfHeaderVersion::from_header(header).check(accept_additional_version)?;
    table_driver::tables(
        &Decoded { header, data },
        table_driver::Declared {
            file_size: file.size(),
            header_size: u64::from(header.e_ehsize(endian)),
            section_offset: header.e_shoff(endian),
            direct_sections: header.e_shnum(endian),
            program_offset: header.e_phoff(endian),
        },
    )
}

impl elf::ObjectRow for SectionHeader64<LittleEndian> {
    fn read<'a>(&self, names: &'a [u8]) -> Result<Option<elf::Row<'a>>, ()> {
        elf::read_row!(self, names)
    }
}
