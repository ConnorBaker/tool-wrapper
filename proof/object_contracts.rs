//! Section-row contracts from object 0.41's ELF64, endian and StringTable APIs.

use crate::elf_wire_rows::{file_range, name_in, name_index, row_kind};
use object::LittleEndian;
use object::elf::{SectionFlags, SectionHeader64, SectionType};
use object::read::{ReadRef, StringTable, elf::SectionHeader};
use vstd::prelude::*;

verus! {
#[verifier::external_type_specification]
pub struct ExLittleEndian(LittleEndian);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(E)]
pub struct ExSection<E: object::Endian>(SectionHeader64<E>);

#[verifier::external_type_specification]
pub struct ExSectionType(SectionType);

#[verifier::external_type_specification]
pub struct ExSectionFlags(SectionFlags);

#[verifier::external_type_specification]
#[verifier::external_body]
#[verifier::reject_recursive_types(R)]
pub struct ExStringTable<'a, R: ReadRef<'a>>(StringTable<'a,R>);

#[verifier::external_trait_specification]
pub trait ExPod: Copy + 'static {
    type ExternalTraitSpecificationFor: object::Pod;
}

#[verifier::external_trait_specification]
pub trait ExEndian: std::fmt::Debug + Default + Clone + Copy + PartialEq + Eq + 'static {
    type ExternalTraitSpecificationFor: object::Endian;
}

#[verifier::external_trait_specification]
pub trait ExReadRef<'a>: Copy + Clone {
    type ExternalTraitSpecificationFor: ReadRef<'a>;
}

// The enabled unaligned types have exactly the initialized ELF wire bytes.
// Cast receipts connect these bytes to the original file in elf_wire_tables.
pub uninterp spec fn wire<H,E>(row: &H, endian: E) -> Option<Seq<u8>>;

pub open spec fn row_bytes(row: &SectionHeader64<LittleEndian>) -> Seq<u8> {
    wire(row, LittleEndian).unwrap()
}

#[verifier::external_body]
pub proof fn little_endian_row(row: &SectionHeader64<LittleEndian>)
    ensures wire(row, LittleEndian) is Some, row_bytes(row).len() == 64,
{}

#[verifier::external_trait_specification]
#[verifier::external_trait_private_bound(object::read::private::Sealed)]
pub trait ExSectionHeader: std::fmt::Debug + object::Pod {
    type ExternalTraitSpecificationFor: SectionHeader;
    type Endian: object::Endian;
    fn sh_type(&self, endian: Self::Endian) -> (r: SectionType)
        ensures wire(self,endian) matches Some(bytes) ==> r.0 == row_kind(bytes).kind;
    fn sh_flags(&self, endian: Self::Endian) -> (r: SectionFlags)
        ensures wire(self,endian) matches Some(bytes) ==> (r.0 & 0x800 != 0) == row_kind(bytes).compressed;
    fn sh_name(&self, endian: Self::Endian) -> (r: u32)
        ensures wire(self,endian) matches Some(bytes) ==> r == name_index(bytes);
    fn file_range(&self, endian: Self::Endian) -> (r: Option<(u64,u64)>)
        ensures wire(self,endian) matches Some(bytes) ==> r == file_range(bytes);
}

// Only an eager table constructed from a slice has this fixed byte view.
pub uninterp spec fn loaded<'a,R: ReadRef<'a>>(table: &StringTable<'a,R>) -> Option<Seq<u8>>;

pub assume_specification<'a,R:ReadRef<'a>>[StringTable::<'a,R>::new](names: &'a [u8]) -> (r: StringTable<'a,R>)
    ensures loaded(&r) == Some(names@);

pub assume_specification<'a,R:ReadRef<'a>>[StringTable::<'a,R>::get](table: &StringTable<'a,R>, offset: u32) -> (r: Result<&'a [u8], ()>)
    ensures loaded(table) matches Some(bytes) ==> name_in(bytes, offset as int, bytes.len() as int) == match r {
        Ok(name) => Some(name@),
        Err(()) => None,
    };
}
