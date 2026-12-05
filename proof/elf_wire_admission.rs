//! Refine the version and table driver from the pinned ELF64 header read.

use crate::{
    elf::Tables,
    elf_exact_read as exact,
    elf_typed_reads::Positioned,
    elf_wire_rows::{WireRow, word},
    elf_wire_tables::{
        self as wire, Error, Header, ImageData, Raw, ReadError, Reader, Slices, Views, WireTables,
        declared, header_fields,
    },
    metadata_cache::{
        self as cache, CacheState, Slot,
        history::{self, ReadFailure},
    },
    table_driver::{self, Declared, ElfHeaderVersion, Identified, Rejection, Source, Start, Trace},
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

spec fn candidate<R: wire::ImageData>(data: R) -> Candidate<R> {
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

trait Image<'a>: wire::Views<'a> {
    spec fn accepts(self, fields: ElfHeaderVersion) -> bool;

    fn length(self) -> (r: u64) ensures r == self.size();

    fn policy(self, fields: ElfHeaderVersion) -> (r: bool)
        requires self.size() >= 64, self.read_fault(0, 64).is_none(),
            supported(candidate(self).ident), fields == candidate(self).observed.version,
            fields.version > 1,
        ensures r == self.accepts(fields);
}

trait AdmissionImage<'a>: Image<'a> + Slices<'a> {}
impl<'a, R: Image<'a> + Slices<'a>> AdmissionImage<'a> for R {}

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

struct HeaderRead<R> { image: R }

spec fn allowed<'a,R: AdmissionImage<'a>>(data: R) -> Set<table_driver::Request> {
    wire::requests(&candidate(data).observed.source)
}

impl<R: wire::Reader> HeaderRead<R> {
    fn read_header_at<'a>(&self, at: u64, state: &mut R::State) -> (r: Result<Candidate<R>, Error>)
        where R: AdmissionImage<'a>
        requires at == 0, self.image.size() >= 64, self.image.ready(allowed(self.image), old(state)),
        ensures self.image.ready(allowed(self.image), final(state)),
            final(state).calls() == old(state).calls().push((0u64,64u64)),
            r == match self.image.read_fault(0, 64) {
                Some(read_fault) => Err(Error::Io(read_fault)), None => Ok(candidate(self.image)),
            },
    {
        proof { wire::request_bound(&candidate(self.image).observed.source); }
        let reader = Positioned::<_, 64>(Raw { source: self.image, allowed: Ghost(allowed(self.image)) });
        let reply = reader.read_at(at, state);
        let header = reply?;
        proof { assert(header.bytes@ =~= self.image.image().take(64)); }
        Ok(observed_header(self.image, header.bytes, self.image.length()))
    }
}

fn parse<'a, R: AdmissionImage<'a>>(data: &HeaderRead<R>, state: &mut R::State) -> (r: Result<Candidate<R>, Error>)
    requires data.image.size() >= 64, data.image.ready(allowed(data.image), old(state)),
    ensures data.image.ready(allowed(data.image), final(state)),
        final(state).calls() == old(state).calls().push((0u64,64u64)),
        r == if let Some(read_fault) = data.image.read_fault(0, 64) { Err(Error::Io(read_fault)) }
        else {
            let h = candidate(data.image);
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

impl<'a, R: AdmissionImage<'a>> Start<'a> for Initial<R> {
    type Error = Error;
    type Observed = WireTables<R>;

    closed spec fn ready(&self, state: &R::State) -> bool {
        candidate(self.data).observed.source.ready(state)
    }
    closed spec fn size(&self) -> u64 { self.data.size() }
    closed spec fn identified(&self) -> Result<Identified<Self::Observed>, Error> {
        if let Some(read_fault) = self.data.read_fault(0, 64) { Err(Error::Io(read_fault)) }
        else if supported(candidate(self.data).ident) { Ok(candidate(self.data).observed) }
        else { Err(identification_error()) }
    }
    closed spec fn policy(&self, fields: ElfHeaderVersion) -> bool { self.data.accepts(fields) }
    proof fn observed_ready(&self, state: &R::State) {}
    closed spec fn diagnostic(fault: Rejection) -> Error {
        match fault {
            Rejection::Malformed => Error::Format("malformed ELF"),
            Rejection::UnsupportedVersion => Error::Format("unsupported ELF object-file version"),
        }
    }

    fn length(&self) -> u64 { self.data.length() }

    fn header(&self, state: &mut R::State) -> Result<Identified<Self::Observed>, Error> {
        let unsupported = Error::Format("unsupported ELF64 little-endian identifier");
        let reader = HeaderRead { image: self.data };
        let result = parse(&reader, state);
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

spec fn admission_trace<'a, R: AdmissionImage<'a>>(data: R) -> Seq<table_driver::Request> {
    if data.size() < 64 { Seq::empty() } else if preflight(data).is_some() {
        seq![(0u64, 64u64)]
    } else {
        let h = candidate(data).observed;
        table_driver::through(&h.source, table_driver::inspection(&h.source, h.declared).1, seq![(0u64, 64u64)])
    }
}

fn admitted_image<'a, R: AdmissionImage<'a>>(data: R, state: &mut R::State) -> (r: Result<Tables<'a, WireRow>, Error>)
    requires data.size() == data.image().len(), (Initial { data }).ready(old(state)),
        old(state).calls() == Seq::empty(),
    ensures r == match preflight(data) {
            Some(error) => Err(error),
            None => {
                let h = candidate(data).observed;
                table_driver::inspect(&h.source, h.declared)
            },
        },
        (Initial { data }).ready(final(state)), final(state).calls() == admission_trace(data),
        wire::trace_law(&candidate(data).observed.source, final(state).calls(), wire::io(r)),
        r matches Ok(t) ==> data.size() >= 64 && data.read_fault(0, 64).is_none() &&
            supported(candidate(data).ident) &&
            (candidate(data).observed.version.version == 1 ||
                candidate(data).observed.version.version > 1 && data.accepts(candidate(data).observed.version)) &&
            wire::from_image(data.image(), candidate(data).observed.source.header, data, t),
{
    let result = table_driver::admit(Initial { data }, state);
    proof {
        let h = candidate(data).observed;
        if preflight(data).is_none() {
            wire::structural_trace(&h.source, h.declared);
        } else {
            wire::request_bound(&h.source);
        }
        if let Ok(t) = &result {
            wire::prove_from_image(data, h.source.header, h.declared, t);
        }
    }
    result
}

struct FileState<D, A> {
    io: (D,A),
    cache: Tracked<CacheState>,
    calls: Ghost<Seq<table_driver::Request>>,
    checkpoints: Ghost<Seq<(D, A)>>,
}

impl<D, A> Trace for FileState<D, A> {
    closed spec fn calls(&self) -> Seq<table_driver::Request> { self.calls@ }
}

struct FileImage<'a, C, R, D, A> {
    slots: &'a [C],
    source: R,
    origin: Ghost<(D, A)>,
}

impl<C, R: Copy, D, A> Copy for FileImage<'_, C, R, D, A> {}
impl<C, R: Copy, D, A> Clone for FileImage<'_, C, R, D, A> {
    fn clone(&self) -> Self { *self }
}

impl<C, R: wire::ImageData, D, A> wire::ImageData for FileImage<'_, C, R, D, A> {
    closed spec fn image(self) -> Seq<u8> { self.source.image() }
    closed spec fn size(self) -> u64 { self.source.size() }
    closed spec fn read_fault(self, at: u64, n: u64) -> Option<ReadFailure> { self.source.read_fault(at,n) }
}

spec fn outcome<T>(reply: Result<T, ReadFailure>) -> Option<ReadFailure> {
    match reply { Ok(_) => None, Err(e) => Some(e) }
}

spec fn honors_hits<R: ImageData>(source: R, allowed: Set<table_driver::Request>) -> bool {
    forall|p: table_driver::Request, q: table_driver::Request|
        #[trigger] allowed.contains(p) && #[trigger] allowed.contains(q) &&
        source.read_fault(p.0,p.1) is None && source.read_fault(q.0,q.1) is Some ==>
            !(p.0 <= q.0 && q.0 + q.1 <= p.0 + p.1)
}

impl<'a, C, R: Image<'a>, D: exact::Reader, A: exact::Allocator> FileImage<'a, C, R, D, A> {
    // A positioned failure is observable only for a physical load. The
    // fixed wire decision must agree with enabled environment outcomes.
    spec fn agrees(self, allowed: Set<table_driver::Request>) -> bool {
        &&& honors_hits(self,allowed)
        &&& forall|d0: D, a0: A, d1: D, a1: A, at: u64, n: u64, reply: Result<Vec<u8>, ReadFailure>|
            #[trigger] exact::exact_effect(d0,a0,d1,a1,at,n,reply) && allowed.contains((at,n)) &&
                exact::compatible(d0,a0) && n > 0 && at + n <= self.size() &&
                d0.image() == self.image() && d0.permitted_calls() == self.origin@.0.permitted_calls() &&
                a0.permitted_reservations() == self.origin@.1.permitted_reservations() ==>
                    self.read_fault(at,n) == outcome(reply)
    }

    spec fn effect(self, before: (D,A), after: (D,A), request: table_driver::Request) -> bool {
        let (at,n) = request;
        exists|reply: Result<Vec<u8>,ReadFailure>|
            #[trigger] exact::exact_effect(before.0,before.1,after.0,after.1,at,n,reply) &&
                outcome(reply) == self.read_fault(at,n)
    }
}

// Compute the retained prefix and load requests from the logical demands.
// A hit, an empty range, and a rejected range all leave the cache unchanged.
spec fn retained_prefix<R: wire::ImageData>(source: R, calls: Seq<table_driver::Request>)
    -> (Seq<cache::Block>, Seq<table_driver::Request>)
    decreases calls.len(),
{
    if calls.len() == 0 { (Seq::empty(), Seq::empty()) }
    else {
        let (at,n) = calls.last();
        let (kept,loads) = retained_prefix(source,calls.drop_last());
        if n != 0 && at + n <= source.size() && cache::misses(kept,kept.len() as int,at,n) {
            let after = if source.read_fault(at,n) is None {
                kept.push((at,source.image().subrange(at as int, at+n)))
            } else { kept };
            (after, loads.push((at,n)))
        } else { (kept,loads) }
    }
}

spec fn successful_blocks<R: ImageData>(data: R, kept: Seq<cache::Block>) -> bool {
    forall|i:int| 0 <= i < kept.len() ==>
        data.read_fault((#[trigger] kept[i]).0, kept[i].1.len() as u64) is None
}

proof fn covered_read<'a,R: ImageData>(data: R, allowed: Set<table_driver::Request>, kept: Seq<cache::Block>, at: u64, n: u64)
    requires honors_hits(data,allowed), history::valid(data.image(),kept,allowed), successful_blocks(data,kept),
        allowed.contains((at,n)), !cache::misses(kept,kept.len() as int,at,n),
    ensures data.read_fault(at,n) is None,
{
    let i = choose|i:int| 0 <= i < kept.len() && cache::covers(kept[i],at,n);
    let p = history::key(kept[i]);
    assert(allowed.contains(p) && data.read_fault(p.0,p.1) is None);
}

proof fn physical_prefix<'a, R: Slices<'a>>(source: &WireTables<R>, calls: Seq<table_driver::Request>, fault: Option<ReadFailure>)
    requires wire::follows(source,calls,fault), honors_hits(source.data,wire::requests(source)),
        source.data.size() == source.data.image().len(),
    ensures ({
        let (kept,loads) = retained_prefix(source.data,calls);
        &&& history::valid(source.data.image(),kept,wire::requests(source))
        &&& successful_blocks(source.data,kept)
        &&& loads.len() <= wire::requests(source).len()
        &&& if fault is Some {
            loads.len() > 0 && loads.last() == calls.last() && history::keys(kept) == loads.drop_last()
        } else { history::keys(kept) == loads }
    }),
    decreases calls.len(),
{
    if calls.len() == 0 { return; }
    let data = source.data;
    let allowed = wire::requests(source);
    let prefix = calls.drop_last();
    let (at,n) = calls.last();
    assert(wire::follows(source,prefix,None)) by {
        assert forall|i:int| 0 <= i < prefix.len() implies {
            let q = #[trigger] prefix[i];
            allowed.contains(q) && wire::positioned_fault(data,q.0,q.1) is None
        } by { assert(prefix[i] == calls[i]); }
    }
    physical_prefix(source,prefix,None);
    let (kept,loads) = retained_prefix(data,prefix);
    if n != 0 && at + n <= data.size() {
        if cache::misses(kept,kept.len() as int,at,n) {
            history::room(data.image(),kept,allowed,at,n);
            if fault is None {
                let part = data.image().subrange(at as int,at+n);
                history::keep(data.image(),kept,allowed,at,n,part);
                let after = kept.push((at,part));
                assert(history::keys(after) =~= loads.push((at,n)));
                assert(successful_blocks(data,after));
            } else { assert(loads.push((at,n)).drop_last() =~= loads); }
        } else { covered_read(data,allowed,kept,at,n); }
    }
}

impl<'a, C: Slot, R: Image<'a>, D: exact::Reader, A: exact::Allocator> wire::Reader for FileImage<'a,C,R,D,A> {
    type State = FileState<D,A>;

    closed spec fn ready(self, allowed: Set<table_driver::Request>, state: &Self::State) -> bool {
        let cache = state.cache@@;
        let steps = state.checkpoints@;
        &&& self.agrees(allowed)
        &&& self.size() == self.image().len()
        &&& self.image() == state.io.0.image()
        &&& exact::compatible(state.io.0,state.io.1)
        &&& state.io.0.permitted_calls() == self.origin@.0.permitted_calls()
        &&& state.io.1.permitted_reservations() == self.origin@.1.permitted_reservations()
        &&& allowed.len() <= self.slots.len()
        &&& cache::owns(self.slots@,cache)
        &&& history::valid(self.image(),cache.blocks,allowed)
        &&& successful_blocks(self,cache.blocks)
        &&& (cache.blocks,cache.loads) == retained_prefix(self,state.calls@)
        &&& steps.len() == cache.loads.len() + 1
        &&& steps.first() == self.origin@ && steps.last() == state.io
        &&& forall|i:int| 0 <= i < cache.loads.len() ==>
            self.effect(steps[i],steps[i+1],#[trigger] cache.loads[i])
    }
}

impl<'a,C,R: Image<'a>,D,A> wire::Views<'a> for FileImage<'a,C,R,D,A> {
    open spec fn rows(bytes: &'a [u8], count: usize) -> &'a [WireRow] { R::rows(bytes,count) }
    closed spec fn bytes(self, at: u64, n: u64) -> &'a [u8] { self.source.bytes(at,n) }
    proof fn rows_at(bytes: &'a [u8], count: usize) { R::rows_at(bytes,count); }
    proof fn bytes_at(self, at: u64, n: u64) { self.source.bytes_at(at,n); }
    fn byte_base(bytes: &[u8]) -> *const u8 { R::byte_base(bytes) }
    fn cast_rows(bytes: &'a [u8], count: usize) -> &'a [WireRow] { R::cast_rows(bytes,count) }
}

impl<'a,C,R: Image<'a>,D,A> Image<'a> for FileImage<'a,C,R,D,A> {
    closed spec fn accepts(self, fields: ElfHeaderVersion) -> bool { self.source.accepts(fields) }
    fn length(self) -> u64 { self.source.length() }
    fn policy(self, fields: ElfHeaderVersion) -> bool { self.source.policy(fields) }
}

impl<'a,C: Slot,R: Image<'a>,D: exact::Reader,A: exact::Allocator> Slices<'a> for FileImage<'a,C,R,D,A> {
    fn read_bytes_at(self, at: u64, n: u64, state: &mut Self::State, allowed: Ghost<Set<table_driver::Request>>)
        -> (r: Result<&'a [u8], Error>)
    {
        let ghost before = *state;
        let ghost kept = before.cache@@.blocks;
        let ghost in_bounds = at + n <= self.size();
        let ghost cold = cache::misses(kept,kept.len() as int,at,n);
        let ghost fetch = in_bounds && n > 0 && cold;
        let size = self.length();
        proof {
            if in_bounds && n > 0 {
                if cold {
                    history::room(self.image(),kept,allowed@,at,n);
                } else {
                    covered_read(self,allowed@,kept,at,n);
                }
            }
        }
        // A terminal error leaves this driver immediately. Take the
        // diagnostic from the native call that produced it.
        let mut pending = None;
        let reply = exact::cached(
            &mut state.io, self.slots, size, at, n, &mut pending, &mut state.cache,
        );
        let ghost step = state.io;
        let ghost loads = before.cache@@.loads;
        let ghost steps = before.checkpoints@;
        let ghost updated = if fetch { steps.push(step) } else { steps };
        proof {
            if fetch {
                let proposed = match reply {
                    Ok(part) => {
                        let value = choose|b:Vec<u8>| b@ == part@ &&
                            exact::exact_effect(before.io.0,before.io.1,step.0,step.1,at,n,Ok(b));
                        Ok(value)
                    },
                    Err(()) => Err(pending.unwrap()),
                };
                assert(exact::exact_effect(before.io.0,before.io.1,step.0,step.1,at,n,proposed));
                assert(outcome(proposed) == self.read_fault(at,n));
                assert(pending == outcome(proposed));
                assert(steps.last() == before.io);
                assert(exists|value: Result<Vec<u8>,ReadFailure>|
                    #[trigger] exact::exact_effect(steps.last().0,steps.last().1,step.0,step.1,at,n,value) &&
                        outcome(value) == self.read_fault(at,n)) by {
                    assert(exact::exact_effect(steps.last().0,steps.last().1,step.0,step.1,at,n,proposed));
                }
                assert(self.effect(steps.last(),step,(at,n)));
                if let Ok(part) = reply {
                    history::keep(self.image(),kept,allowed@,at,n,part@);
                }
                assert forall|i:int| 0 <= i < state.cache@@.loads.len() implies
                    self.effect(updated[i],updated[i+1],#[trigger] state.cache@@.loads[i]) by {
                    if i < loads.len() {
                        assert(state.cache@@.loads[i] == loads[i]);
                        assert(updated[i] == steps[i] && updated[i+1] == steps[i+1]);
                    } else {
                        assert(updated[i] == steps.last() && updated[i+1] == step);
                    }
                }
            }
            assert(pending == wire::positioned_fault(self,at,n));
            assert(reply.is_ok() == wire::available(self,at,n));
            assert(state.io.0.permitted_calls() == before.io.0.permitted_calls());
            assert(state.io.1.permitted_reservations() == before.io.1.permitted_reservations());
            assert(steps.first() == updated.first());
            if let Ok(part) = reply {
                self.bytes_at(at,n);
                assert(part@ =~= self.bytes(at,n)@);
                assert(part == self.bytes(at,n));
            }
        }
        state.checkpoints = Ghost(updated);
        state.calls = Ghost(before.calls@.push((at,n)));
        proof {
            assert(state.calls@.drop_last() =~= before.calls@);
            assert(retained_prefix(self,state.calls@) == (state.cache@@.blocks,state.cache@@.loads));
            assert forall|i:int| 0 <= i < state.cache@@.blocks.len() implies
                self.read_fault((#[trigger] state.cache@@.blocks[i]).0,state.cache@@.blocks[i].1.len() as u64) is None by {
                if i < kept.len() {
                    assert(state.cache@@.blocks[i] == kept[i]);
                } else {
                    assert(state.cache@@.blocks[i].0 == at && state.cache@@.blocks[i].1.len() == n);
                }
            }
        }
        match (reply,pending) {
            (Ok(part),_) => Ok(part),
            (Err(()), Some(e)) => Err(Error::Io(e)),
            (Err(()), None) => Err(Error::Format("metadata bytes unavailable")),
        }
    }
}

// Live file composition: the parser's reply comes from this cache, and
// every physical load owns a contiguous reader/allocator checkpoint.
fn admitted_file<'a,C: Slot,R: Image<'a>,D: exact::Reader,A: exact::Allocator>(
    data: FileImage<'a,C,R,D,A>, state: &mut FileState<D,A>,
) -> (r: Result<Tables<'a, WireRow>, Error>)
    requires data.ready(allowed(data),old(state)), old(state).calls@ == Seq::empty(),
    ensures r == table_driver::admission(Initial { data }),
        final(state).calls@ == admission_trace(data),
        data.ready(allowed(data),final(state)),
        wire::trace_law(&candidate(data).observed.source, final(state).calls@, wire::io(r)),
        final(state).cache@@.loads.len() <= cache::SLOTS,
        if wire::io(r) is Some {
            final(state).cache@@.loads.len() > 0 &&
            final(state).cache@@.loads.last() == final(state).calls@.last() &&
            history::keys(final(state).cache@@.blocks) == final(state).cache@@.loads.drop_last()
        } else {
            history::keys(final(state).cache@@.blocks) == final(state).cache@@.loads
        },
        r matches Ok(t) ==> wire::from_image(data.image(),candidate(data).observed.source.header,data,t),
{
    let result = admitted_image(data,state);
    proof {
        let source = &candidate(data).observed.source;
        wire::request_bound(source);
        physical_prefix(source,state.calls@,wire::io(result));
    }
    result
}

}
