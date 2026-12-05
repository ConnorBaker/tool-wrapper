//! Refine the version and table driver from the pinned ELF64 header read.

use crate::{
    elf::Tables,
    elf_wire_rows::WireRow,
    elf_wire_tables::{
        self as wire, Error, ReadError, Slices, WireTables, declared, header_fields,
    },
    metadata_cache::{SLOTS, history},
    table_driver::{self, ElfHeaderVersion, Identified, Rejection, Start},
};
use vstd::bytes::{spec_u16_from_le_bytes, spec_u32_from_le_bytes};
use vstd::prelude::*;

verus! {

struct Ident {
    magic: u32,
    class: u8,
    data: u8,
    version: u8,
}

// The POD contract interprets the fixed magic as a little-endian word.
mod elf {
    use super::*;
    pub(super) const ELFMAG: u32 = 0x464c457f;
    pub(super) const EV_CURRENT: u8 = 1;
}

struct LittleEndian;

impl LittleEndian {
    fn from_big_endian(big_endian: bool) -> (endian: Option<Self>)
        ensures endian.is_some() == !big_endian,
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/little_endian.rs")) }
}

impl Ident {
    fn e_ident(&self) -> (r: &Self) ensures r == self, { self }
    fn is_type_64(&self) -> (r: bool) ensures r, { true }
    fn is_class_32(&self) -> (r: bool) ensures r == (self.class == 1), { self.class == 1 }
    fn is_class_64(&self) -> (r: bool) ensures r == (self.class == 2), { self.class == 2 }
    fn is_little_endian(&self) -> (r: bool) ensures r == (self.data == 1), { self.data == 1 }
    fn is_big_endian(&self) -> (r: bool) ensures r == (self.data == 2), { self.data == 2 }

    fn is_supported(&self) -> (r: bool)
        ensures r == (self.magic == elf::ELFMAG && self.class == 2 &&
            (self.data == 1 || self.data == 2) && self.version == 1),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/header_supported.rs")) }

    fn endian(&self) -> (r: Result<LittleEndian, Error>)
        ensures r.is_ok() == (self.data != 2),
    { include!(concat!(env!("OBJECT_ELF_FIELDS"), "/header_endian.rs")) }
}

struct Candidate<R> {
    ident: Ident,
    observed: Identified<WireTables<R>>,
}

impl<R> Candidate<R> {
    fn is_supported(&self) -> (r: bool)
        ensures r == (self.ident.magic == elf::ELFMAG && self.ident.class == 2 &&
            (self.ident.data == 1 || self.ident.data == 2) && self.ident.version == 1),
    { self.ident.is_supported() }
}

spec fn candidate<'a, R: Slices<'a>>(data: R) -> Candidate<R> {
    let raw = data.image().take(64);
    Candidate {
        ident: Ident { magic: spec_u32_from_le_bytes(raw.subrange(0, 4)),
            class: raw[4], data: raw[5], version: raw[6] },
        observed: Identified {
            source: WireTables { header: header_fields(raw), data },
            declared: declared(data.size(), raw),
            version: ElfHeaderVersion {
                file_type: spec_u16_from_le_bytes(raw.subrange(16, 18)),
                machine: spec_u16_from_le_bytes(raw.subrange(18, 20)),
                os_abi: raw[7], abi_version: raw[8],
                version: spec_u32_from_le_bytes(raw.subrange(20, 24)),
            },
        },
    }
}

spec fn supported(ident: Ident) -> bool {
    ident.magic == elf::ELFMAG && ident.class == 2 && ident.data == 1 && ident.version == 1
}

trait Image<'a>: Slices<'a> {
    spec fn accepts(self, fields: ElfHeaderVersion) -> bool;

    fn length(self) -> (r: u64) ensures r == self.size();

    fn read_header_at(self, at: u64) -> (r: Result<Candidate<Self>, Error>)
        requires at == 0, self.size() >= 64,
        ensures r == match self.errno(0, 64) {
            Some(errno) => Err(Error::Io(errno)),
            None => Ok(candidate(self)),
        };

    fn policy(self, fields: ElfHeaderVersion) -> (r: bool)
        requires self.size() >= 64, self.errno(0, 64).is_none(),
            supported(candidate(self).ident), fields == candidate(self).observed.version,
            fields.version > 1,
        ensures r == self.accepts(fields);
}

struct HeaderRead<R> { image: R, read: Ghost<bool> }

impl<R> HeaderRead<R> {
    fn read_header_at<'a>(&mut self, at: u64) -> (r: Result<Candidate<R>, Error>)
        where R: Image<'a>
        requires at == 0, old(self).image.size() >= 64, !old(self).read@,
        ensures final(self).image == old(self).image, final(self).read@,
            r == match old(self).image.errno(0, 64) {
                Some(errno) => Err(Error::Io(errno)), None => Ok(candidate(old(self).image)),
            },
    {
        self.read = Ghost(true);
        self.image.read_header_at(at)
    }
}

fn parse<'a, R: Image<'a>>(data: &mut HeaderRead<R>) -> (r: Result<Candidate<R>, Error>)
    requires old(data).image.size() >= 64, !old(data).read@,
    ensures final(data).image == old(data).image, final(data).read@,
        r == if let Some(errno) = old(data).image.errno(0, 64) { Err(Error::Io(errno)) }
        else {
            let h = candidate(old(data).image);
            if h.ident.magic == elf::ELFMAG && h.ident.class == 2 &&
                (h.ident.data == 1 || h.ident.data == 2) && h.ident.version == 1 { Ok(h) }
            else { Err(Error::Format("Unsupported ELF header")) }
        },
{ include!(concat!(env!("OBJECT_ELF_FIELDS"), "/header_parse.rs")) }

struct Initial<R> { data: R }

spec fn identification_error() -> Error { Error::Format("unsupported ELF64 little-endian identifier") }

// Error precedence before any table request. A successful preflight means
// the identifier and version allow the table decoder to see this header.
spec fn preflight<'a, R: Image<'a>>(data: R) -> Option<Error> {
    let h = candidate(data);
    let v = h.observed.version;
    if data.size() < 64 { Some(Error::Format("malformed ELF")) }
    else if let Some(errno) = data.errno(0, 64) { Some(Error::Io(errno)) }
    else if !supported(h.ident) { Some(identification_error()) }
    else if v.version == 0 { Some(Error::Format("malformed ELF")) }
    else if v.version > 1 && !data.accepts(v) { Some(Error::Format("unsupported ELF object-file version")) }
    else { None }
}

impl<'a, R: Image<'a>> Start<'a> for Initial<R> {
    type Error = Error;
    type Observed = WireTables<R>;

    closed spec fn size(&self) -> u64 { self.data.size() }
    closed spec fn identified(&self) -> Result<Identified<Self::Observed>, Error> {
        if let Some(errno) = self.data.errno(0, 64) { Err(Error::Io(errno)) }
        else if supported(candidate(self.data).ident) { Ok(candidate(self.data).observed) }
        else { Err(identification_error()) }
    }
    closed spec fn policy(&self, fields: ElfHeaderVersion) -> bool { self.data.accepts(fields) }
    closed spec fn diagnostic(fault: Rejection) -> Error {
        match fault {
            Rejection::Malformed => Error::Format("malformed ELF"),
            Rejection::UnsupportedVersion => Error::Format("unsupported ELF object-file version"),
        }
    }

    fn length(&self) -> u64 { self.data.length() }

    fn header(&self) -> Result<Identified<Self::Observed>, Error> {
        let unsupported = Error::Format("unsupported ELF64 little-endian identifier");
        let h = match parse(&mut HeaderRead { image: self.data, read: Ghost(false) }) {
            Ok(h) => h,
            Err(error @ Error::Io(_)) => return Err(error),
            Err(Error::Format(_)) => return Err(unsupported),
        };
        if h.ident.endian().is_err() { return Err(unsupported); }
        Ok(h.observed)
    }

    fn allows(self, fields: ElfHeaderVersion) -> bool { self.data.policy(fields) }

    fn reject(fault: Rejection) -> Error {
        match fault {
            Rejection::Malformed => Error::Format("malformed ELF"),
            Rejection::UnsupportedVersion => Error::Format("unsupported ELF object-file version"),
        }
    }
}

fn admitted_image<'a, R: Image<'a>>(data: R) -> (r: Result<Tables<'a, WireRow>, Error>)
    requires data.size() == data.image().len(),
    ensures r == match preflight(data) {
            Some(error) => Err(error),
            None => {
                let h = candidate(data).observed;
                table_driver::inspect(&h.source, h.declared)
            },
        },
        r matches Ok(t) ==> data.size() >= 64 && data.errno(0, 64).is_none() &&
            supported(candidate(data).ident) &&
            (candidate(data).observed.version.version == 1 ||
                candidate(data).observed.version.version > 1 && data.accepts(candidate(data).observed.version)) &&
            wire::from_image(data.image(), candidate(data).observed.source.header, data, t),
{
    let result = table_driver::admit(Initial { data });
    proof {
        if let Ok(t) = &result {
            let h = candidate(data).observed;
            wire::prove_from_image(data, h.source.header, h.declared, t);
        }
    }
    result
}

// Scoped object reads supply membership in this same set. A hit or failed
// miss uses no new slot, including when authorized regions overlap.
proof fn cache_prefix<'a, R: Slices<'a>>(source: &WireTables<R>, reads: Seq<history::Request>) -> (consumed: nat)
    requires history::permitted(source.data.image(), wire::requests(source), reads),
    ensures ({
        let (blocks, loads, errno) = history::schedule(source.data.image(), Seq::empty(), reads);
        let fault = match errno { Some(e) => Some((loads.last(), e)), None => None };
        &&& loads.len() <= SLOTS
        &&& history::valid(source.data.image(), blocks, wire::requests(source))
        &&& history::keys(blocks) == if errno is Some { loads.drop_last() } else { loads }
        &&& consumed <= reads.len() && (errno is None ==> consumed == reads.len())
        &&& history::schedule(source.data.image(), Seq::empty(), reads.take(consumed as int)) ==
            (blocks, loads, errno)
        &&& history::schedule(source.data.image(), Seq::empty(),
            history::frozen(reads, fault)) == (blocks, loads, errno)
    }),
{
    wire::request_bound(source);
    history::admitted_prefix(source.data.image(), Seq::empty(), wire::requests(source), reads);
    let (_, loads, errno) = history::schedule(source.data.image(), Seq::empty(), reads);
    let loaded = if errno is Some { loads.drop_last() } else { loads };
    assert(history::keys(Seq::empty()) + loaded =~= loaded);
    history::static_errno(source.data.image(), Seq::empty(), wire::requests(source), reads)
}

}
