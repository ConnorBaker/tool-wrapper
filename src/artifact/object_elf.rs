//! Decode bounded, positioned metadata with the pinned object reader.

use super::{Artifact, ElfHeaderVersion, elf, malformed_elf};
use crate::file_bytes::{range_end, read_until, within};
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
        for cell in &self.blocks {
            if let Some((start, bytes)) = cell.get() {
                if let Some(slice) = within(bytes, *start, offset, count) {
                    return Ok(slice);
                }
            } else {
                let bytes = read(offset, count).map_err(|error| {
                    self.read_error.set(Some(error));
                })?;
                return Ok(&cell.get_or_init(|| (offset, bytes)).1);
            }
        }
        Err(())
    }
}

impl<'a> ReadRef<'a> for Metadata<'a, '_> {
    fn len(self) -> Result<u64, ()> {
        Ok(self.file.size())
    }

    fn read_bytes_at(self, offset: u64, count: u64) -> Result<&'a [u8], ()> {
        range_end(offset, count, self.file.size()).ok_or(())?;
        if count == 0 {
            return Ok(&[]);
        }
        if let Artifact::Bytes(bytes) = self.file {
            return within(bytes, 0, offset, count).ok_or(());
        }
        self.cache
            .read(offset, count, |at, len| self.file.read(at, len))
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

pub(super) fn tables<'a>(
    file: &'a Artifact<'_>,
    cache: &'a Cache,
    accept_additional_version: fn(ElfHeaderVersion) -> bool,
) -> io::Result<elf::Tables<'a, SectionHeader64<LittleEndian>>> {
    type Header = FileHeader64<LittleEndian>;
    let data = Metadata { file, cache };
    if file.size() < size_of::<Header>() as u64 {
        return Err(malformed_elf());
    }
    let unsupported = || io::Error::other("the output isn't a 64-bit little-endian ELF file");
    let header =
        Header::parse(data).map_err(|_| cache.read_error.take().unwrap_or_else(unsupported))?;
    let endian = header.endian().map_err(|_| unsupported())?;
    ElfHeaderVersion::from_header(header).check(accept_additional_version)?;
    let header_size = u64::from(header.e_ehsize(endian));
    if header_size < size_of::<Header>() as u64 || header.e_shnum(endian) >= abi::SHN_LORESERVE {
        return Err(malformed_elf());
    }

    let rows = cache.result(header.section_headers(endian, data))?;
    if rows
        .first()
        .is_none_or(|row| row.sh_type(endian) != abi::SHT_NULL)
    {
        return Err(malformed_elf());
    }
    let index = cache.result(header.section_strings_index(endian, data))?;
    let names = rows.get(index.0).ok_or_else(malformed_elf)?;
    if index.0 == 0 || names.sh_type(endian) != abi::SHT_STRTAB {
        return Err(malformed_elf());
    }
    if names.sh_flags(endian).contains(abi::SHF_COMPRESSED) {
        return Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "cannot read compressed ELF section names",
        ));
    }
    let strings = cache.result(names.data(endian, data))?;
    if !strings.is_empty() && (strings.first() != Some(&0) || strings.last() != Some(&0)) {
        return Err(malformed_elf());
    }
    let phoff = header.e_phoff(endian);
    if (phoff == 0) != (cache.result(header.phnum(endian, data))? == 0) {
        return Err(malformed_elf());
    }
    let programs = cache.result(header.program_headers(endian, data))?;
    Ok(elf::Tables {
        headers: elf::Headers {
            size: file.size(),
            header_size,
            section_headers: (header.e_shoff(endian), size_of_val(rows) as u64),
            program_headers: (phoff, size_of_val(programs) as u64),
        },
        rows,
        names: strings,
    })
}

impl elf::ObjectRow for SectionHeader64<LittleEndian> {
    fn read<'a>(&self, names: &'a [u8]) -> Result<Option<elf::Row<'a>>, ()> {
        if self.sh_type(LittleEndian) == abi::SHT_NULL {
            return Ok(None);
        }
        // In an empty table index zero still denotes an unnamed section.
        let name = if names.is_empty() && self.sh_name(LittleEndian) == 0 {
            &[][..]
        } else {
            self.name(
                LittleEndian,
                StringTable::lazy(NameBytes(names), 0, names.len() as u64),
            )
            .map_err(|_| ())?
        };
        Ok(Some(elf::Row {
            name,
            range: self.file_range(LittleEndian),
            compressed: self.sh_flags(LittleEndian).contains(abi::SHF_COMPRESSED),
        }))
    }
}
