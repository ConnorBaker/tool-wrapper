//! Refine the version and table driver from the pinned ELF64 header read.

use crate::{
    elf::{self as editor, Tables},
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
    sections,
    table_driver::{
        self, Declared, ElfHeaderVersion, Identified, Rejection, Request, Source, Start, Terminal,
        Trace,
    },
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

    fn policy(self, fields: ElfHeaderVersion, before:Ghost<Seq<Request>>,
        visit:&mut Ghost<Option<table_driver::PolicyVisit>>) -> (r: bool)
        requires self.size() >= 64, supported(candidate(self).ident),
            fields == candidate(self).observed.version,
            fields.version > 1, old(visit)@ is None, before@ == seq![(0u64,64u64)],
        ensures r == self.accepts(fields),
            final(visit)@ == Some(table_driver::PolicyVisit { fields, accepted:r, before:before@ });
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
            old(state).terminal() is None,
        ensures self.image.ready(allowed(self.image), final(state)),
            final(state).calls() == old(state).calls().push((0u64,64u64)),
            header_reply(Ok(candidate(self.image)), r, final(state).terminal()),
    {
        proof { wire::request_bound(&candidate(self.image).observed.source); }
        let reader = Positioned::<_, 64>(Raw { source: self.image, allowed: Ghost(allowed(self.image)) });
        let reply = reader.read_at(at, state);
        let header = reply?;
        proof { assert(header.bytes@ =~= self.image.image().take(64)); }
        Ok(observed_header(self.image, header.bytes, self.image.length()))
    }
}

spec fn header_reply<T>(expected: Result<T, Error>, actual: Result<T, Error>, terminal: Terminal) -> bool {
    match terminal {
        None => actual == expected,
        Some((key, e)) => key == (0u64,64u64) && actual == Err(Error::Io(e)),
    }
}

fn parse<'a, R: AdmissionImage<'a>>(data: &HeaderRead<R>, state: &mut R::State) -> (r: Result<Candidate<R>, Error>)
    requires data.image.size() >= 64, data.image.ready(allowed(data.image), old(state)),
        old(state).terminal() is None,
    ensures data.image.ready(allowed(data.image), final(state)),
        final(state).calls() == old(state).calls().push((0u64,64u64)),
        header_reply({
            let h = candidate(data.image);
            if h.ident.magic == elf::ELFMAG && h.ident.class == 2 &&
                (h.ident.data == 1 || h.ident.data == 2) && h.ident.version == 1 { Ok(h) }
            else { Err(Error::Format("Unsupported ELF header")) }
        }, r, final(state).terminal()),
{ include!(concat!(env!("OBJECT_ELF_FIELDS"), "/header_parse.rs")) }

struct Initial<R> { data: R }

spec fn identification_error() -> Error { Error::Format("unsupported ELF64 little-endian identifier") }

impl<'a, R: AdmissionImage<'a>> Start<'a> for Initial<R> {
    type Error = Error;
    type Observed = WireTables<R>;

    closed spec fn ready(&self, state: &R::State) -> bool {
        candidate(self.data).observed.source.ready(state)
    }
    closed spec fn size(&self) -> u64 { self.data.size() }
    closed spec fn identified(&self) -> Result<Identified<Self::Observed>, Error> {
        if supported(candidate(self.data).ident) { Ok(candidate(self.data).observed) }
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

    fn allows(self, fields: ElfHeaderVersion, state:&R::State, visit:&mut Ghost<Option<table_driver::PolicyVisit>>) -> bool {
        self.data.policy(fields,Ghost(state.calls()),visit)
    }

    fn reject(fault: Rejection) -> Error {
        match fault {
            Rejection::Malformed => Error::Format("malformed ELF"),
            Rejection::UnsupportedVersion => Error::Format("unsupported ELF object-file version"),
        }
    }
}

spec fn admission_effect<'a, R: AdmissionImage<'a>>(
    data: R, result: Result<Tables<'a, WireRow>, Error>, calls: Seq<Request>, terminal: Terminal,
) -> bool {
    let start = Initial { data };
    table_driver::refines(table_driver::admission(start), table_driver::admission_reads(start),
        result, calls, terminal, |error: Error| wire::read_failure(error))
}

fn admitted_image<'a, R: AdmissionImage<'a>>(data: R, state: &mut R::State,
    visit:&mut Ghost<Option<table_driver::PolicyVisit>>) -> (r: Result<Tables<'a, WireRow>, Error>)
    requires data.size() == data.image().len(), (Initial { data }).ready(old(state)),
        old(state).calls() == Seq::empty(), old(state).terminal() is None, old(visit)@ is None,
    ensures final(visit)@ == table_driver::policy_visit(Initial { data },final(state).calls(),final(state).terminal()),
        admission_effect(data, r, final(state).calls(), final(state).terminal()),
        (Initial { data }).ready(final(state)),
        wire::trace_law(&candidate(data).observed.source, final(state).calls(), final(state).terminal()),
        r matches Ok(t) ==> data.size() >= 64 &&
            supported(candidate(data).ident) &&
            (candidate(data).observed.version.version == 1 ||
                candidate(data).observed.version.version > 1 && data.accepts(candidate(data).observed.version)) &&
            wire::from_image(data.image(), candidate(data).observed.source.header, data, t),
{
    let result = table_driver::admit(Initial { data }, state, visit);
    proof {
        let candidate = candidate(data);
        let h = candidate.observed;
        let v = h.version.version;
        if data.size() >= 64 && supported(candidate.ident) && (v == 1 || v > 1 && data.accepts(h.version)) {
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
    calls: Ghost<Seq<Request>>,
    terminal: Ghost<Terminal>,
    checkpoints: Ghost<Seq<(D, A)>>,
}

impl<D, A> Trace for FileState<D, A> {
    closed spec fn calls(&self) -> Seq<Request> { self.calls@ }
    closed spec fn terminal(&self) -> Terminal { self.terminal@ }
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
}

spec fn outcome<T>(reply: Result<T, ReadFailure>) -> Option<ReadFailure> {
    match reply { Ok(_) => None, Err(e) => Some(e) }
}

spec fn effect<D: exact::Reader,A: exact::Allocator>(
    before: (D,A), after: (D,A), request: Request, error: Option<ReadFailure>,
) -> bool {
    let (at,n) = request;
    exists|reply: Result<Vec<u8>,ReadFailure>|
        #[trigger] exact::exact_effect(before.0,before.1,after.0,after.1,at,n,reply) &&
            outcome(reply) == error
}

spec fn load_error(terminal: Terminal, i: int, count: nat) -> Option<ReadFailure> {
    match terminal {
        Some((_,error)) if i + 1 == count => Some(error),
        _ => None,
    }
}

impl<'a, C: Slot, R: Image<'a>, D: exact::Reader, A: exact::Allocator> wire::Reader for FileImage<'a,C,R,D,A> {
    type State = FileState<D,A>;

    closed spec fn ready(self, allowed: Set<Request>, state: &Self::State) -> bool {
        let cache = state.cache@@;
        let steps = state.checkpoints@;
        &&& self.size() == self.image().len()
        &&& self.image() == state.io.0.image()
        &&& exact::compatible(state.io.0,state.io.1)
        &&& state.io.0.permitted_calls() == self.origin@.0.permitted_calls()
        &&& state.io.1.permitted_reservations() == self.origin@.1.permitted_reservations()
        &&& allowed.len() <= self.slots.len()
        &&& cache::owns(self.slots@,cache)
        &&& forall|i:int| 0 <= i < state.calls@.len() ==> allowed.contains(#[trigger] state.calls@[i])
        &&& (cache.blocks,cache.loads) == history::schedule(self.image(),state.calls@,state.terminal@ is Some)
        &&& state.terminal@ matches Some((key,_)) ==>
            state.calls@.last() == key && history::may_fail(self.image(),state.calls@)
        &&& steps.len() == cache.loads.len() + 1
        &&& steps.first() == self.origin@ && steps.last() == state.io
        &&& forall|i:int| 0 <= i < cache.loads.len() ==>
            effect(steps[i],steps[i+1],#[trigger] cache.loads[i],
                load_error(state.terminal@,i,cache.loads.len()))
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
    fn policy(self, fields: ElfHeaderVersion, before:Ghost<Seq<Request>>,
        visit:&mut Ghost<Option<table_driver::PolicyVisit>>) -> bool {
        self.source.policy(fields,before,visit)
    }
}

impl<'a,C: Slot,R: Image<'a>,D: exact::Reader,A: exact::Allocator> Slices<'a> for FileImage<'a,C,R,D,A> {
    fn read_bytes_at(self, at: u64, n: u64, state: &mut Self::State, allowed: Ghost<Set<Request>>)
        -> (r: Result<&'a [u8], Error>)
    {
        let ghost before = *state;
        let ghost kept = before.cache@@.blocks;
        let ghost in_bounds = at + n <= self.size();
        let ghost cold = cache::misses(kept,kept.len() as int,at,n);
        let ghost fetch = in_bounds && n > 0 && cold;
        proof {
            history::bounded_prefix(self.image(),allowed@,before.calls@,false);
            if fetch { history::room(self.image(),kept,allowed@,at,n); }
        }
        // Observe a failure only at the enabled native load.
        let mut pending = None;
        let reply = exact::cached(
            &mut state.io, self.slots, self.length(), at, n, &mut pending, &mut state.cache,
        );
        let ghost terminal = match pending { Some(e) => Some(((at,n),e)), None => None };
        let ghost step = state.io;
        let ghost loads = before.cache@@.loads;
        let ghost steps = before.checkpoints@;
        let ghost updated = if fetch { steps.push(step) } else { steps };
        proof {
            let after = state.cache@@;
            if fetch {
                assert(after.loads =~= loads.push((at,n)));
                assert(after.loads.drop_last() =~= loads);
                assert(after.loads.last() == (at,n));
                let proposed = match reply {
                    Ok(part) => {
                        let value = choose|b:Vec<u8>| b@ == part@ &&
                            exact::exact_effect(before.io.0,before.io.1,step.0,step.1,at,n,Ok(b));
                        Ok(value)
                    },
                    Err(()) => Err(pending.unwrap()),
                };
                assert(exact::exact_effect(before.io.0,before.io.1,step.0,step.1,at,n,proposed));
                assert(pending == outcome(proposed));
                assert(steps.last() == before.io);
                assert(effect(steps.last(),step,(at,n),pending));
            }
            assert forall|i:int| 0 <= i < after.loads.len() implies
                effect(updated[i],updated[i+1],#[trigger] after.loads[i],load_error(terminal,i,after.loads.len())) by {
                if i < loads.len() {
                    assert(after.loads[i] == loads[i]);
                    assert(updated[i] == steps[i] && updated[i+1] == steps[i+1]);
                } else {
                    assert(updated[i] == steps.last() && updated[i+1] == step);
                }
            }
            if let Ok(part) = reply {
                self.bytes_at(at,n);
                assert(part@ =~= self.bytes(at,n)@);
                assert(part == self.bytes(at,n));
            }
            assert(steps.first() == updated.first());
            assert(pending.is_some() ==> fetch);
            assert(pending.is_none() ==> reply.is_ok() == in_bounds);
        }
        state.checkpoints = Ghost(updated);
        state.calls = Ghost(before.calls@.push((at,n)));
        state.terminal = Ghost(terminal);
        proof {
            assert(state.calls@.drop_last() =~= before.calls@);
            assert forall|i:int| 0 <= i < state.calls@.len() implies allowed@.contains(#[trigger] state.calls@[i]) by {
                if i < before.calls@.len() { assert(state.calls@[i] == before.calls@[i]); }
            }
            assert(history::schedule(self.image(),state.calls@,terminal is Some) == (state.cache@@.blocks,state.cache@@.loads));
        }
        match (reply,pending) {
            (Ok(part),_) => Ok(part),
            (Err(()), Some(e)) => Err(Error::Io(e)),
            (Err(()), None) => Err(Error::Format("metadata bytes unavailable")),
        }
    }
}

// Pinned parser and live cache share a descriptor and allocator history.
// The stable image supplies the request shape; the native cache supplies the
// ordered prefix and any terminal error that ended it.
fn admitted_file<'a,C: Slot,R: Image<'a>,D: exact::Reader,A: exact::Allocator>(
    data: FileImage<'a,C,R,D,A>, state: &mut FileState<D,A>,
    visit:&mut Ghost<Option<table_driver::PolicyVisit>>,
) -> (r: Result<Tables<'a, WireRow>, Error>)
    requires data.ready(allowed(data),old(state)), old(state).calls@ == Seq::empty(),
        old(state).terminal@ is None, old(visit)@ is None,
    ensures final(visit)@ == table_driver::policy_visit(Initial { data },final(state).calls(),final(state).terminal()),
        admission_effect(data,r,final(state).calls@,final(state).terminal@),
        data.ready(allowed(data),final(state)),
        wire::trace_law(&candidate(data).observed.source, final(state).calls@, final(state).terminal@),
        final(state).cache@@.loads.len() <= cache::SLOTS,
        final(state).terminal@ matches Some((key,_)) ==>
            final(state).cache@@.loads.len() > 0 && final(state).cache@@.loads.last() == key,
        r matches Ok(t) ==> wire::from_image(data.image(),candidate(data).observed.source.header,data,t),
{
    let result = admitted_image(data,state,visit);
    proof {
        wire::request_bound(&candidate(data).observed.source);
        history::bounded_prefix(data.image(),allowed(data),state.calls@,state.terminal@ is Some);
    }
    result
}

// Interpret the actual admitted tables before the editor starts its payload effects.
fn edit_file<'a, C: Slot, R: Image<'a>, D: exact::Reader, A: exact::Allocator,
    E: sections::Edits<Error = Error>>(
    data: FileImage<'a, C, R, D, A>, state: &mut FileState<D, A>, io: &mut E, name: &[u8],
    visit: &mut Ghost<Option<table_driver::PolicyVisit>>,
) -> (run: (Result<bool,Error>, Ghost<Result<Tables<'a,WireRow>,Error>>))
    requires data.ready(allowed(data),old(state)), old(state).calls@ == Seq::empty(),
        old(state).terminal@ is None, old(io).image() == data.image(),
        old(io).visits().len() == 0, old(io).payload() is Ready, old(visit)@ is None,
    ensures ({
        let (result, metadata) = run;
        let planned = editor::plan(old(io),editor::layout(old(io),name@,metadata@));
        &&& admission_effect(data,metadata@,final(state).calls@,final(state).terminal@)
        &&& final(visit)@ == table_driver::policy_visit(Initial { data },final(state).calls@,final(state).terminal@)
        &&& data.ready(allowed(data),final(state))
        &&& sections::edited(old(io),final(io),planned,result)
        &&& metadata@ matches Err(error) ==> result == Err(error) && *final(io) == *old(io)
    }),
{
    let tables = admitted_file(data,state,visit);
    let ghost observed = tables;
    let layout = editor::prepare(&*io,name,tables);
    let result = sections::edit(io,layout);
    (result,Ghost(observed))
}

}
