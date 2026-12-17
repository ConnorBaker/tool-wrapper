//! Pinned ELF64 identification and field contracts for a shared slice.

use crate::elf_wire_rows::wire_value;
use object::LittleEndian;
use object::elf::{DataEncoding, FileClass, FileHeader64, FileType, FileVersion, Ident, Machine, OsAbi};
use object::read::{Error, ReadRef, elf::FileHeader};
use vstd::prelude::*;

verus! {
#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(E)]
pub struct ExHeader<E: object::Endian>(FileHeader64<E>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExError(Error);

#[verifier::external_type_specification]
pub struct ExFileType(FileType);
#[verifier::external_type_specification]
pub struct ExMachine(Machine);
#[verifier::external_type_specification]
pub struct ExIdent(Ident);
#[verifier::external_type_specification]
pub struct ExFileClass(FileClass);
#[verifier::external_type_specification]
pub struct ExDataEncoding(DataEncoding);
#[verifier::external_type_specification]
pub struct ExFileVersion(FileVersion);
#[verifier::external_type_specification]
pub struct ExOsAbi(OsAbi);

// The witness below selects the actual unaligned FileHeader64<LittleEndian>
// layout and the stable ReadRef implementation for shared byte slices.
pub uninterp spec fn little_header<H>() -> bool;
pub uninterp spec fn borrowed_bytes<R>(source: R) -> Option<Seq<u8>>;
pub uninterp spec fn header_bytes<H>(h: &H) -> Seq<u8>;

pub open spec fn supported(bytes: Seq<u8>) -> bool {
    bytes.len() >= 64 && bytes[0] == 0x7f && bytes[1] == b'E' && bytes[2] == b'L' && bytes[3] == b'F'
        && bytes[4] == 2 && (bytes[5] == 1 || bytes[5] == 2) && bytes[6] == 1
}

pub open spec fn admitted(bytes: Seq<u8>) -> bool {
    supported(bytes) && bytes[5] == 1
}

#[verifier::external_body]
pub proof fn borrowed_header(bytes: &[u8])
    ensures little_header::<FileHeader64<LittleEndian>>(), borrowed_bytes(bytes) == Some(bytes@),
{}

#[verifier::external_trait_specification]
#[verifier::external_trait_private_bound(object::read::private::Sealed)]
pub trait ExFileHeader: std::fmt::Debug + object::Pod {
    type ExternalTraitSpecificationFor: FileHeader;
    type Endian: object::Endian;
    type Word: Into<u64> + Default + Copy;

    fn parse<'a,R: ReadRef<'a>>(reader: R) -> (r: Result<&'a Self, Error>)
        ensures little_header::<Self>() ==> (borrowed_bytes(reader) matches Some(bytes) ==>
            ((r is Ok) == supported(bytes) && (r matches Ok(h) ==> header_bytes(h) == bytes.take(64))));

    fn endian(&self) -> (r: Result<Self::Endian, Error>)
        ensures little_header::<Self>() ==> (r is Ok) == (header_bytes(self)[5] != 2);
}

// Concrete getters are the declared ELF64 fields at the offsets asserted by
// object_layout. Open enumeration wrappers preserve their raw values.
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_ident](
    header: &FileHeader64<E>,
) -> (r: &Ident)
    ensures little_header::<FileHeader64<E>>() ==>
        (r.os_abi.0 == header_bytes(header)[7] && r.abi_version == header_bytes(header)[8]);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_type](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: FileType) ensures little_header::<FileHeader64<E>>() ==> r.0 == wire_value!(header_bytes(header),16,u16);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_machine](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: Machine) ensures little_header::<FileHeader64<E>>() ==> r.0 == wire_value!(header_bytes(header),18,u16);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_version](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: u32) ensures little_header::<FileHeader64<E>>() ==> r == wire_value!(header_bytes(header),20,u32);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_phoff](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: <FileHeader64<E> as FileHeader>::Word) ensures little_header::<FileHeader64<E>>() ==> r == wire_value!(header_bytes(header),32,u64);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_shoff](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: <FileHeader64<E> as FileHeader>::Word) ensures little_header::<FileHeader64<E>>() ==> r == wire_value!(header_bytes(header),40,u64);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_ehsize](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: u16) ensures little_header::<FileHeader64<E>>() ==> r == wire_value!(header_bytes(header),52,u16);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_phentsize](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: u16) ensures little_header::<FileHeader64<E>>() ==> r == wire_value!(header_bytes(header),54,u16);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_shnum](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: u16) ensures little_header::<FileHeader64<E>>() ==> r == wire_value!(header_bytes(header),60,u16);
}
