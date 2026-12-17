//! Decode bounded, positioned metadata with the pinned object reader.

use super::table_driver::{self, Identified, Rejection};
use super::{
    Artifact, ElfHeaderVersion, FileArtifact, elf, malformed_elf, metadata_cache, object_header,
    object_layout, object_row,
};
use crate::file_bytes::{read_until, within};
use object::LittleEndian;
use object::elf::{self as abi, FileHeader64, ProgramHeader64, SectionHeader64};
use object::read::ReadRef;
use object::read::elf::{FileHeader, SectionHeader};
use std::cell::{Cell, OnceCell};
use std::io;
use std::ops::Range;

#[cfg(kani)]
#[path = "../../proof/object_elf.rs"]
mod kani_proofs;

// These object APIs request at most the file header, section zero, the complete
// section header table and the section-name table. Returning a slice
// already stored in a cell lets object borrow it through later reads.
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
    pub(super) const fn new() -> Self {
        Self {
            blocks: [const { OnceCell::new() }; metadata_cache::SLOTS],
            read_error: Cell::new(None),
        }
    }

    fn result<T>(&self, parsed: object::read::Result<T>) -> io::Result<T> {
        self.finish(parsed, malformed_elf)
    }

    fn finish<T, D>(
        &self,
        parsed: Result<T, D>,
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

    fn file_bytes_at(&self, open: &FileArtifact<'_>, offset: u64, count: u64) -> Result<&[u8], ()> {
        self.with_pending(|error| {
            metadata_cache::bytes_at(
                open.size,
                offset,
                count,
                &self.blocks,
                error,
                &mut { open.file },
                |file, at, len| super::read_file(file, at, len),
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
            Artifact::File(open) => self.cache.file_bytes_at(open, offset, count),
        }
    }

    fn read_bytes_at_until(self, range: Range<u64>, delimiter: u8) -> Result<&'a [u8], ()> {
        let len = range.end.checked_sub(range.start).ok_or(())?;
        read_until(self.read_bytes_at(range.start, len)?, delimiter).ok_or(())
    }
}

type Header = FileHeader64<LittleEndian>;

macro_rules! field_layout {
    ($record:ty, $($field:ident: $at:literal,)+) => {
        $(assert!(std::mem::offset_of!($record, $field) == $at);)+
    };
}

macro_rules! identification {
    ($($name:ident = $value:literal),+) => {
        $(assert!(abi::$name.0 == $value);)+
    };
}

// The positioned-read contracts use these exact widths at any file offset.
const _: () = {
    assert!(size_of::<Header>() == 64 && align_of::<Header>() == 1);
    assert!(size_of::<SectionHeader64<LittleEndian>>() == 64);
    assert!(align_of::<SectionHeader64<LittleEndian>>() == 1);
    assert!(size_of::<ProgramHeader64<LittleEndian>>() as u64 == table_driver::PROGRAM_HEADER_SIZE);
    object_layout::fields!(
        field_layout,
        Header,
        abi::Ident,
        SectionHeader64<LittleEndian>
    );
    object_layout::identification!(identification);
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
        let parsed = self
            .data
            .read_bytes_at(0, size_of::<Header>() as u64)
            .and_then(object_header::parse);
        let header = self.data.cache.finish(parsed, unsupported)?;
        let (declared, version) = object_header::fields(header, self.length());
        Ok(Identified {
            source: Decoded {
                header,
                data: self.data,
            },
            declared,
            version,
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

    fn sections(&self) -> io::Result<&'a [object_row::Header]> {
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

    fn strings(&self, row: &object_row::Header) -> io::Result<&'a [u8]> {
        self.data.cache.result(row.data(LittleEndian, self.data))
    }

    fn program_count(&self) -> io::Result<u32> {
        self.data
            .cache
            .result(self.header.phnum(LittleEndian, self.data))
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
) -> io::Result<elf::Tables<'a>> {
    table_driver::admit(Initial {
        data: Metadata { file, cache },
        policy: accept_additional_version,
    })
}
