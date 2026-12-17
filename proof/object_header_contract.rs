//! Pinned ELF64 identification and field contracts for a shared slice.

use crate::{elf_wire_rows::wire_value, object_layout as layout};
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
    let magic = layout::E_IDENT as int + layout::EI_MAGIC;
    let endian = bytes[layout::EI_DATA as int];
    &&& bytes.len() >= 64 && bytes.subrange(magic,magic + 4) == b"\x7fELF"@
    &&& bytes[layout::EI_CLASS as int] == 2 && (endian == 1 || endian == 2)
    &&& bytes[layout::EI_VERSION as int] == 1
}

pub open spec fn admitted(bytes: Seq<u8>) -> bool {
    supported(bytes) && bytes[layout::EI_DATA as int] == 1
}

pub proof fn admission_prefix(bytes: Seq<u8>)
    requires bytes.len() >= 64,
    ensures admitted(bytes.take(64)) == admitted(bytes),
{
    let magic = layout::E_IDENT as int + layout::EI_MAGIC;
    assert(bytes.take(64).subrange(magic, magic + 4) =~= bytes.subrange(magic, magic + 4));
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
        ensures little_header::<Self>() ==> (r is Ok) == (header_bytes(self)[layout::EI_DATA as int] != 2);
}

// Concrete getters are the declared ELF64 fields at the offsets asserted by
// object_layout. Open enumeration wrappers preserve their raw values.
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_ident](
    header: &FileHeader64<E>,
) -> (r: &Ident)
    ensures little_header::<FileHeader64<E>>() ==>
        (r.os_abi.0 == header_bytes(header)[layout::EI_OSABI as int] && r.abi_version == header_bytes(header)[layout::EI_ABIVERSION as int]);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_type](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: FileType) ensures little_header::<FileHeader64<E>>() ==> r.0 == wire_value!(header_bytes(header),layout::E_TYPE,u16);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_machine](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: Machine) ensures little_header::<FileHeader64<E>>() ==> r.0 == wire_value!(header_bytes(header),layout::E_MACHINE,u16);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_version](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: u32) ensures little_header::<FileHeader64<E>>() ==> r == wire_value!(header_bytes(header),layout::E_VERSION,u32);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_phoff](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: <FileHeader64<E> as FileHeader>::Word) ensures little_header::<FileHeader64<E>>() ==> r == wire_value!(header_bytes(header),layout::E_PHOFF,u64);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_shoff](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: <FileHeader64<E> as FileHeader>::Word) ensures little_header::<FileHeader64<E>>() ==> r == wire_value!(header_bytes(header),layout::E_SHOFF,u64);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_ehsize](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: u16) ensures little_header::<FileHeader64<E>>() ==> r == wire_value!(header_bytes(header),layout::E_EHSIZE,u16);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_phentsize](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: u16) ensures little_header::<FileHeader64<E>>() ==> r == wire_value!(header_bytes(header),layout::E_PHENTSIZE,u16);
pub assume_specification<E: object::Endian>[<FileHeader64<E> as FileHeader>::e_shnum](
    header: &FileHeader64<E>, endian: <FileHeader64<E> as FileHeader>::Endian,
) -> (r: u16) ensures little_header::<FileHeader64<E>>() ==> r == wire_value!(header_bytes(header),layout::E_SHNUM,u16);
}
