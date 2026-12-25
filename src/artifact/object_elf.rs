//! Rust errors reported by ELF inspection and editing.

use std::io::{Error, ErrorKind};

#[cfg(kani)]
#[path = "../../proof/artifact/object_elf.rs"]
mod kani_proofs;

pub(super) fn malformed_elf() -> Error {
    Error::other("the output is a malformed ELF file")
}

pub(super) fn identification() -> Error {
    Error::other("the output isn't a 64-bit little-endian ELF file")
}

pub(super) fn unsupported_version() -> Error {
    Error::new(
        ErrorKind::Unsupported,
        "unsupported ELF object-file version",
    )
}

pub(super) fn compressed_names() -> Error {
    Error::new(
        ErrorKind::Unsupported,
        "cannot read compressed ELF section names",
    )
}

pub(super) fn compressed_section() -> Error {
    Error::new(
        ErrorKind::Unsupported,
        "cannot edit a compressed ELF section in place",
    )
}
