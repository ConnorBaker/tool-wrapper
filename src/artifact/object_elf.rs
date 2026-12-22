//! Back each ELF window with a direct memory borrow or one owned file read.

use super::storage::Positioned;
use super::table_driver::{Rejection, Source, memory};
use super::{Artifact, malformed_elf};
use std::io;

#[cfg(kani)]
#[path = "../../proof/object_elf.rs"]
mod kani_proofs;

impl Source for Artifact<'_> {
    type Error = io::Error;

    fn length(&self) -> u64 {
        self.size()
    }

    fn read<'a>(&'a self, at: u64, count: u64, storage: &'a mut Vec<u8>) -> io::Result<&'a [u8]> {
        match self {
            Self::Bytes(bytes) => Ok(memory(bytes, at, count)),
            Self::File(_) if count == 0 => Ok(&[]),
            Self::File(open) => {
                let mut file = open.file;
                *storage = file.read_owned(at, count)?;
                Ok(storage)
            }
        }
    }

    fn reject(fault: Rejection) -> io::Error {
        match fault {
            Rejection::Identification => {
                io::Error::other("the output isn't a 64-bit little-endian ELF file")
            }
            Rejection::Malformed => malformed_elf(),
            Rejection::UnsupportedVersion => io::Error::new(
                io::ErrorKind::Unsupported,
                "unsupported ELF object-file version",
            ),
            Rejection::CompressedNames => io::Error::new(
                io::ErrorKind::Unsupported,
                "cannot read compressed ELF section names",
            ),
        }
    }
}
