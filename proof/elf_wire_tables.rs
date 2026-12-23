//! Denotation of ELF64 admission in terms of the original image and requested ranges.

use crate::{
    elf::{Headers, TableValues},
    elf_wire_rows::{self, row_kind, wire_value},
    native_artifact::Error,
    object_header::{admitted, declaration, revision},
    object_layout as layout,
    table_driver::{Declared, ElfHeaderVersion, Observation, PolicyVisit, Request, Terminal},
};
use vstd::prelude::*;

verus! {
// Out-of-bounds declarations carry no authority to read.
pub(super) open spec fn region(image:Seq<u8>, at:u64, n:u64, before:Seq<Request>)
    -> Observation<Seq<u8>>
{
    if at+n <= image.len() {
        (Ok(image.subrange(at as int,at+n)),before.push((at,n)))
    } else { (Err(Error::Malformed),before) }
}

pub(super) open spec fn rows(image:Seq<u8>, at:u64, n:u64) -> Seq<Seq<u8>> {
    Seq::new(n as nat, |i:int| elf_wire_rows::row_at(image,at,i))
}

pub(super) open spec fn index(h:Declared,zero:Seq<u8>) -> int {
    if h.name_index == 0xffff { wire_value!(zero,layout::SH_LINK,u32) as int }
    else if h.name_index < 0xff00 { h.name_index as int } else { 0 }
}

pub(super) open spec fn programs(h:Declared,zero:Seq<u8>) -> u32 {
    if h.program_count == 0xffff { wire_value!(zero,layout::SH_INFO,u32) } else { h.program_count as u32 }
}

// These extents are mathematical byte counts. An absent program table
// has no origin. Otherwise each declared record occupies exactly 56 bytes.
pub(super) open spec fn spans(h:Declared,rows:u64,programs:u32) -> Option<Headers> {
    let sections_end = h.section_offset + 64 * rows;
    let programs_end = h.program_offset + 56 * programs;
    let shape = if programs == 0 { h.program_offset == 0 }
        else { h.program_offset > 0 && h.program_stride == 56 };
    if shape && h.header_size <= h.file_size && sections_end <= h.file_size && programs_end <= h.file_size {
        Some(Headers {
            size:h.file_size,
            header_size:h.header_size,
            section_headers:h.section_offset..sections_end as u64,
            program_headers:h.program_offset..programs_end as u64,
        })
    } else { None }
}

// The section array fixes the strings and both extended fields for the whole plan.
pub(super) open spec fn named(
    image:Seq<u8>,h:Declared,n:u64,before:Seq<Request>,
) -> Observation<TableValues> {
    let rs = rows(image,h.section_offset,n);
    let i = index(h,rs[0]);
    let malformed = Err(Error::Malformed);
    if row_kind(rs[0]).kind != 0 || !(0 < i < n) || row_kind(rs[i]).kind != 3 { (malformed,before) }
    else if row_kind(rs[i]).compressed { (Err(Error::CompressedNames),before) }
    else {
        let (at,len) = elf_wire_rows::file_range(rs[i]).unwrap();
        let (table,calls) = region(image,at,len,before);
        let spans = spans(h,n,programs(h,rs[0]));
        let value = match (table,spans) {
            (Ok(names),Some(headers)) if names.len()==0 || (names[0]==0 && names.last()==0) =>
                Ok(TableValues { headers,rows:rs,names }),
            _ => malformed,
        };
        (value,calls)
    }
}

pub(super) open spec fn counted(
    image:Seq<u8>,h:Declared,n:u64,before:Seq<Request>,
) -> Observation<TableValues> {
    if n == 0 || n > u32::MAX || h.section_offset + n*64 > image.len() {
        (Err(Error::Malformed),before)
    } else {
        named(image,h,n,before.push((h.section_offset,(n*64) as u64)))
    }
}

pub(super) open spec fn inspection(image:Seq<u8>,h:Declared,before:Seq<Request>)
    -> Observation<TableValues>
{
    let at = h.section_offset;
    if !(h.header_size >= 64 && at > 0 && h.section_stride == 64 && h.direct_sections < 0xff00) {
        (Err(Error::Malformed),before)
    } else if h.direct_sections > 0 {
        counted(image,h,h.direct_sections as u64,before)
    } else if at + 64 <= image.len() {
        let zero = elf_wire_rows::row_at(image,at,0);
        counted(image,h,wire_value!(zero,layout::SH_SIZE,u64),before.push((at,64u64)))
    } else { (Err(Error::Malformed),before) }
}

// The wire format determines whether to consult the policy and exactly
// which fields to deliver. The reply belongs to that single call.
#[verifier::prophetic]
pub(super) open spec fn callable(policy:impl FnOnce(ElfHeaderVersion)->bool) -> bool {
    forall|v:ElfHeaderVersion| v.version > 1 ==> #[trigger] policy.requires((v,))
}

#[verifier::prophetic]
pub(super) open spec fn answered(policy:impl FnOnce(ElfHeaderVersion)->bool, visit:Option<PolicyVisit>) -> bool {
    visit matches Some(v) ==> policy.ensures((v.fields,),v.accepted)
}

pub(super) open spec fn accepted(visit:Option<PolicyVisit>) -> bool {
    visit matches Some(v) && v.accepted
}

pub(super) open spec fn admission(image:Seq<u8>,accept:bool)
    -> (Observation<TableValues>,Option<PolicyVisit>)
{
    let (prefix,calls) = region(image,0,64,Seq::empty());
    let raw = match prefix { Ok(data) => data, Err(_) => Seq::empty() };
    let v = revision(raw);
    if prefix is Err { ((Err(Error::Malformed),calls),None) }
    else if !admitted(raw) { ((Err(Error::Identification),calls),None) }
    else if v.version == 0 { ((Err(Error::Malformed),calls),None) }
    else {
        let visit = if v.version > 1 {
            Some(PolicyVisit { fields:v, accepted:accept, before:calls })
        } else { None };
        let plan = if v.version > 1 && !accept { (Err(Error::UnsupportedVersion),calls) }
            else { inspection(image,declaration(raw,image.len() as u64),calls) };
        (plan,visit)
    }
}

pub(super) open spec fn visit(image:Seq<u8>,accept:bool,calls:Seq<Request>,terminal:Terminal)
    -> Option<PolicyVisit>
{
    if calls.len() == 1 && terminal is Some { None } else { admission(image,accept).1 }
}

pub(super) proof fn bounds(image: Seq<u8>, accept:bool)
    ensures admission(image,accept).0.1.len() <= 4,
{}

}
