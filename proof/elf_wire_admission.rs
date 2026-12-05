//! Refine the version and table driver from the pinned ELF64 header read.

use crate::{
    elf::Tables,
    elf_typed_reads::Positioned,
    elf_wire_rows::{WireRow, word},
    elf_wire_tables::{
        self as wire, Error, Header, Raw, ReadError, Slices, WireTables, declared, header_fields,
    },
    metadata_cache::{
        self as cache,
        history::{self, ReadFailure},
    },
    table_driver::{self, Declared, ElfHeaderVersion, Identified, Rejection, Start},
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

    fn policy(self, fields: ElfHeaderVersion) -> (r: bool)
        requires self.size() >= 64, self.read_fault(0, 64).is_none(),
            supported(candidate(self).ident), fields == candidate(self).observed.version,
            fields.version > 1,
        ensures r == self.accepts(fields);
}

// Interpret only the fields of the POD view modeled by the locked accessors.
fn observed_header<'a, R: Image<'a>>(data: R, bytes: &[u8], size: u64) -> (r: Candidate<R>)
    requires bytes@ == data.image().take(64), bytes.len() == 64, size == data.size(),
    ensures r == candidate(data),
{
    let header = Header {
        e_phoff: u64::from_le_bytes(word(bytes, 32)),
        e_shoff: u64::from_le_bytes(word(bytes, 40)),
        e_phentsize: u16::from_le_bytes(word(bytes, 54)),
        e_phnum: u16::from_le_bytes(word(bytes, 56)),
        e_shentsize: u16::from_le_bytes(word(bytes, 58)),
        e_shnum: u16::from_le_bytes(word(bytes, 60)),
        e_shstrndx: u16::from_le_bytes(word(bytes, 62)),
    };
    Candidate {
        ident: Ident { magic: u32::from_le_bytes(word(bytes, 0)), class: bytes[4], data: bytes[5], version: bytes[6] },
        observed: Identified {
            declared: Declared { file_size: size, header_size: u16::from_le_bytes(word(bytes, 52)) as u64,
                section_offset: header.e_shoff, direct_sections: header.e_shnum, program_offset: header.e_phoff },
            source: WireTables { header, data },
            version: ElfHeaderVersion {
                file_type: u16::from_le_bytes(word(bytes, 16)), machine: u16::from_le_bytes(word(bytes, 18)),
                os_abi: bytes[7], abi_version: bytes[8], version: u32::from_le_bytes(word(bytes, 20)),
            },
        },
    }
}

struct HeaderRead<R> { image: R, reads: Ghost<Seq<table_driver::Request>> }

impl<R> HeaderRead<R> {
    fn read_header_at<'a>(&mut self, at: u64) -> (r: Result<Candidate<R>, Error>)
        where R: Image<'a>
        requires at == 0, old(self).image.size() >= 64, old(self).reads@ == Seq::empty(),
        ensures final(self).image == old(self).image, final(self).reads@ == seq![(0u64, 64u64)],
            r == match old(self).image.read_fault(0, 64) {
                Some(read_fault) => Err(Error::Io(read_fault)), None => Ok(candidate(old(self).image)),
            },
    {
        let mut reader = Positioned::<_, 64>(Raw { source: self.image, calls: self.reads });
        let reply = reader.read_at(at);
        self.reads = reader.0.calls;
        proof { assert(self.reads@ =~= seq![(0u64, 64u64)]); }
        let header = reply?;
        proof { assert(header.bytes@ =~= self.image.image().take(64)); }
        Ok(observed_header(self.image, header.bytes, self.image.length()))
    }
}

fn parse<'a, R: Image<'a>>(data: &mut HeaderRead<R>) -> (r: Result<Candidate<R>, Error>)
    requires old(data).image.size() >= 64, old(data).reads@ == Seq::empty(),
    ensures final(data).image == old(data).image, final(data).reads@ == seq![(0u64, 64u64)],
        r == if let Some(read_fault) = old(data).image.read_fault(0, 64) { Err(Error::Io(read_fault)) }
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
    else if let Some(read_fault) = data.read_fault(0, 64) { Some(Error::Io(read_fault)) }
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
        if let Some(read_fault) = self.data.read_fault(0, 64) { Err(Error::Io(read_fault)) }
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

    fn header(&self, trace: &mut Ghost<Seq<table_driver::Request>>) -> Result<Identified<Self::Observed>, Error> {
        let unsupported = Error::Format("unsupported ELF64 little-endian identifier");
        let mut reader = HeaderRead { image: self.data, reads: Ghost(Seq::empty()) };
        let result = parse(&mut reader);
        *trace = reader.reads;
        let h = match result {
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

spec fn physical<'a, R: Image<'a>>(data: R, calls: Seq<table_driver::Request>, error: Option<ReadFailure>) -> bool {
    let source = candidate(data).observed.source;
    let replies = wire::logical_replies(data, calls);
    let reads = wire::cache_requests(data.size() as int, calls, replies);
    let (kept, loads, failure) = history::schedule(data.image(), Seq::empty(), reads);
    &&& history::permitted(data.image(), wire::requests(&source), reads)
    &&& loads.len() <= cache::SLOTS
    &&& history::valid(data.image(), kept, wire::requests(&source))
    &&& cache::history::keys(kept) == if failure is Some { loads.drop_last() } else { loads }
    &&& failure == match error {
        Some(read_fault) if cache::misses(kept, kept.len() as int, calls.last().0, calls.last().1) => Some(read_fault),
        _ => None,
    }
}

spec fn admission_trace<'a, R: Image<'a>>(data: R) -> Seq<table_driver::Request> {
    if data.size() < 64 { Seq::empty() } else if preflight(data).is_some() {
        seq![(0u64, 64u64)]
    } else {
        let h = candidate(data).observed;
        table_driver::through(&h.source, table_driver::inspection(&h.source, h.declared).1, seq![(0u64, 64u64)])
    }
}

fn admitted_image<'a, R: Image<'a>>(data: R, trace: &mut Ghost<Seq<table_driver::Request>>) -> (r: Result<Tables<'a, WireRow>, Error>)
    requires data.size() == data.image().len(), old(trace)@ == Seq::empty(),
    ensures r == match preflight(data) {
            Some(error) => Err(error),
            None => {
                let h = candidate(data).observed;
                table_driver::inspect(&h.source, h.declared)
            },
        },
        final(trace)@ == admission_trace(data),
        wire::trace_law(&candidate(data).observed.source, final(trace)@, wire::io(r)),
        physical(data, final(trace)@, wire::io(r)),
        r matches Ok(t) ==> data.size() >= 64 && data.read_fault(0, 64).is_none() &&
            supported(candidate(data).ident) &&
            (candidate(data).observed.version.version == 1 ||
                candidate(data).observed.version.version > 1 && data.accepts(candidate(data).observed.version)) &&
            wire::from_image(data.image(), candidate(data).observed.source.header, data, t),
{
    let result = table_driver::admit(Initial { data }, trace);
    proof {
        let h = candidate(data).observed;
        if preflight(data).is_none() {
            wire::structural_trace(&h.source, h.declared);
        } else {
            wire::request_bound(&h.source);
        }
        let replies = wire::logical_replies(data, trace@);
        wire::projected_cache(&h.source, trace@, replies, wire::io(result));
        wire::terminal_fault(&h.source, trace@, Seq::empty(), wire::io(result));
        if let Ok(t) = &result {
            wire::prove_from_image(data, h.source.header, h.declared, t);
        }
    }
    result
}

spec fn file_requests<'a, R: Image<'a>>(data: R) -> Seq<history::Request> {
    let trace = admission_trace(data);
    wire::cache_requests(data.size() as int, trace, wire::logical_replies(data, trace))
}

// Discharge the projected physical schedule by executing the shared cache
// with one authority. The witness lists admission's eligible calls and the
// loader models reads from the given stable image with the chosen faults.
fn replay_admission<'a, R: Image<'a>, C: cache::Slot>(data: R, slots: &[C], image: &[u8],
    reads: &[history::Request], state: &mut Tracked<cache::CacheState>)
    -> (r: (Result<Tables<'a, WireRow>, Error>, Option<ReadFailure>, Ghost<Seq<Result<Seq<u8>, ReadFailure>>>))
    requires
        image@ == data.image(), data.size() == image.len(), reads@ == file_requests(data),
        cache::owns(slots@, old(state)@@), slots.len() >= cache::SLOTS,
        old(state)@@.blocks == Seq::<cache::Block>::empty(),
    ensures ({
        let (result, error, observed) = r;
        let source = candidate(data).observed.source;
        let calls = admission_trace(data);
        let (blocks,loads,_) = history::schedule(image@, Seq::empty(), reads@);
        &&& final(state)@@.owner == old(state)@@.owner
        &&& final(state)@@.blocks == blocks && history::valid(image@, blocks, wire::requests(&source))
        &&& final(state)@@.loads == old(state)@@.loads + loads && loads.len() <= cache::SLOTS
        &&& history::answers(image@, reads@, observed@, error)
        &&& error == match wire::io(result) {
            Some(e) if cache::misses(blocks, blocks.len() as int, calls.last().0, calls.last().1) => Some(e),
            _ => None,
        }
    }),
{
    let mut trace = Ghost(Seq::empty());
    let result = admitted_image(data, &mut trace);
    let ghost source = candidate(data).observed.source;
    let ghost allowed = wire::requests(&source);
    proof { wire::request_bound(&source); }
    let (error, observed) = history::history(slots, image, reads, Ghost(allowed), state);
    (result, error, observed)
}

}
