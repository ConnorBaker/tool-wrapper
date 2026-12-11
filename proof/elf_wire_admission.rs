//! Refine the version and table driver from the pinned ELF64 header read.

use crate::{
    elf::{self as editor, Tables},
    elf_exact_read as exact,
    elf_typed_reads::Positioned,
    elf_wire_rows::{WireRow, read_value, wire_value},
    elf_wire_tables::{
        self as wire, Error, Header, ImageData, ReadError, Slices, Views, WireTables,
    },
    metadata_cache::{
        self as cache, CacheState, Slice, Slot,
        history::{self, ReadFailure},
    },
    sections,
    table_driver::{
        self, Declared, ElfHeaderVersion, Identified, Rejection, Request, Source, Start, Terminal,
        Trace,
    },
};
use vstd::prelude::*;

// The fixed wire layout supplies both the denotation and the instrumented
// view consumed by the pinned object's header identifiers and table methods.
macro_rules! candidate_fields {
    ($get:ident, $bytes:expr, $data:expr, $size:expr) => {{
        let header = Header {
            e_phoff: $get!($bytes, 32, u64),
            e_shoff: $get!($bytes, 40, u64),
            e_phentsize: $get!($bytes, 54, u16),
            e_phnum: $get!($bytes, 56, u16),
            e_shentsize: $get!($bytes, 58, u16),
            e_shnum: $get!($bytes, 60, u16),
            e_shstrndx: $get!($bytes, 62, u16),
        };
        Candidate {
            ident: Ident {
                magic: $get!($bytes, 0, u32),
                class: $get!($bytes, 4, u8),
                data: $get!($bytes, 5, u8),
                version: $get!($bytes, 6, u8),
            },
            observed: Identified {
                source: WireTables {
                    header,
                    data: $data,
                },
                declared: Declared {
                    file_size: $size,
                    header_size: $get!($bytes, 52, u16) as u64,
                    section_offset: header.e_shoff,
                    direct_sections: header.e_shnum,
                    program_offset: header.e_phoff,
                },
                version: ElfHeaderVersion {
                    file_type: $get!($bytes, 16, u16),
                    machine: $get!($bytes, 18, u16),
                    os_abi: $get!($bytes, 7, u8),
                    abi_version: $get!($bytes, 8, u8),
                    version: $get!($bytes, 20, u32),
                },
            },
        }
    }};
}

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
        ensures r == object_identified(*self),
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
        ensures r == object_identified(self.ident),
    { self.ident.is_supported() }
}

spec fn candidate<R: wire::ImageData>(data: R) -> Candidate<R> {
    let raw = data.image().take(64);
    candidate_fields!(wire_value, raw, data, data.size())
}

spec fn object_identified(ident: Ident) -> bool {
    ident.magic == elf::ELFMAG && ident.class == 2 &&
        (ident.data == 1 || ident.data == 2) && ident.version == 1
}

spec fn supported(ident: Ident) -> bool {
    object_identified(ident) && ident.data == 1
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
    candidate_fields!(read_value, bytes, data, size)
}

struct Initial<R> { data: R }

impl<R> Initial<R> {
    fn read_header_at<'a>(&self, at: u64, state: &mut R::State) -> (r: Result<Candidate<R>, Error>)
        where R: AdmissionImage<'a>
        requires at == 0, self.data.size() >= 64, self.data.ready(old(state)),
            old(state).terminal() is None,
        ensures self.data.ready(final(state)),
            final(state).calls() == old(state).calls().push((0u64,64u64)),
            header_reply(Ok(candidate(self.data)), r, final(state).terminal()),
    {
        let reader = Positioned::<R,64>(self.data);
        let reply = reader.read_at(at, state);
        let header = reply?;
        proof { assert(header.bytes@ =~= self.data.image().take(64)); }
        Ok(observed_header(self.data, header.bytes.bytes(), self.data.length()))
    }
}

spec fn header_reply<T>(expected: Result<T, Error>, actual: Result<T, Error>, terminal: Terminal) -> bool {
    table_driver::refines((expected,seq![(0u64,64u64)]),actual,seq![(0u64,64u64)],terminal,|e| wire::read_failure(e))
}

fn parse<'a, R: AdmissionImage<'a>>(data: &Initial<R>, state: &mut R::State) -> (r: Result<Candidate<R>, Error>)
    requires data.data.size() >= 64, data.data.ready(old(state)),
        old(state).terminal() is None,
    ensures data.data.ready(final(state)),
        final(state).calls() == old(state).calls().push((0u64,64u64)),
        header_reply({
            let h = candidate(data.data);
            if object_identified(h.ident) { Ok(h) } else { Err(Error::Malformed) }
        }, r, final(state).terminal()),
{ include!(concat!(env!("OBJECT_ELF_FIELDS"), "/header_parse.rs")) }

fn identify_error(error: Error) -> (r: Error)
    ensures r == match error { Error::Io(_) => error, _ => Error::Identification },
{
    match error { Error::Io(_) => error, _ => Error::Identification }
}

impl<'a, R: AdmissionImage<'a>> Start<'a> for Initial<R> {
    type Error = Error;
    type Observed = WireTables<R>;

    closed spec fn ready(&self, state: &R::State) -> bool {
        candidate(self.data).observed.source.ready(state)
    }
    closed spec fn size(&self) -> u64 { self.data.size() }
    closed spec fn identified(&self) -> Result<Identified<Self::Observed>, Error> {
        if supported(candidate(self.data).ident) { Ok(candidate(self.data).observed) }
        else { Err(Error::Identification) }
    }
    closed spec fn policy(&self, fields: ElfHeaderVersion) -> bool { self.data.accepts(fields) }
    proof fn observed_ready(&self, state: &R::State) {}
    closed spec fn diagnostic(fault: Rejection) -> Error {
        match fault {
            Rejection::Malformed => Error::Malformed,
            Rejection::UnsupportedVersion => Error::UnsupportedVersion,
        }
    }

    fn length(&self) -> u64 { self.data.length() }

    fn header(&self, state: &mut R::State) -> Result<Identified<Self::Observed>, Error> {
        let h = parse(self, state).map_err(identify_error)?;
        if h.ident.endian().is_err() { return Err(Error::Identification); }
        Ok(h.observed)
    }

    fn allows(self, fields: ElfHeaderVersion, state:&R::State, visit:&mut Ghost<Option<table_driver::PolicyVisit>>) -> bool {
        self.data.policy(fields,Ghost(state.calls()),visit)
    }

    fn reject(fault: Rejection) -> Error {
        match fault {
            Rejection::Malformed => Error::Malformed,
            Rejection::UnsupportedVersion => Error::UnsupportedVersion,
        }
    }
}

struct FileState<D, A> {
    io: (D,A),
    cache: Tracked<CacheState>,
    calls: Ghost<Seq<Request>>,
    error: Ghost<Option<ReadFailure>>,
}

impl<D, A> Trace for FileState<D, A> {
    closed spec fn calls(&self) -> Seq<Request> { self.calls@ }
    closed spec fn terminal(&self) -> Terminal {
        let kept = self.cache@@;
        let calls = self.calls@;
        let failed = self.error@ is Some || (
            kept.keys().len() == cache::SLOTS && history::may_fail(kept.image.len(),calls) &&
                kept.keys() == history::retained(kept.image.len(),calls,true)
        );
        if failed { Some((calls.last(),self.error@)) } else { None }
    }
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

// Compose the effects of successful loads and the optional last failure.
spec fn loaded<D: exact::Reader, A: exact::Allocator>(
    origin: (D,A), current: (D,A), blocks: Seq<cache::Retained>, failed: Terminal,
) -> bool
    decreases blocks.len(), if failed matches Some((_,Some(_))) { 1int } else { 0int },
{
    if let Some((request,Some(error))) = failed {
        exists|prior: (D,A)| loaded(origin,prior,blocks,None) &&
            #[trigger] exact::exact_effect(prior,current,request,Err(error))
    } else if blocks.len() == 0 {
        origin == current
    } else {
        let block = blocks.last();
        exists|prior: (D,A)| loaded(origin,prior,blocks.drop_last(),None) &&
            #[trigger] exact::exact_effect(prior,current,cache::interval(block),Ok(block.1))
    }
}

impl<'a,C:Slot,R:Image<'a>,D:exact::Reader,A:exact::Allocator<Placement = C::Placement>> Slices<'a> for FileImage<'a,C,R,D,A> {
    type State = FileState<D,A>;

    closed spec fn ready(self, state: &Self::State) -> bool {
        let cache = state.cache@@;
        let loads = history::load_requests(cache.keys(),state.terminal());
        &&& self.size() == self.image().len()
        &&& self.image() == state.io.0.image()
        &&& exact::compatible(state.io.0,state.io.1)
        &&& state.io.0.permitted_calls() == self.origin@.0.permitted_calls()
        &&& state.io.1.permitted_reservations() == self.origin@.1.permitted_reservations()
        &&& self.slots.len() == cache::SLOTS
        &&& cache.image == self.image()
        &&& cache::owns(self.slots@,cache)
        &&& cache.keys().no_duplicates() && cache.keys().to_set().subset_of(state.calls@.to_set())
        &&& loads.len() <= cache::SLOTS
        &&& cache.keys() == history::retained(self.image().len(),state.calls@,state.terminal() is Some)
        &&& state.terminal() is Some ==> history::may_fail(self.image().len(),state.calls@)
        &&& loaded(self.origin@,state.io,cache.blocks,state.terminal())
    }
    closed spec fn borrowed(self, state: &Self::State, at:u64, n:u64, address:Option<int>) -> bool {
        cache::retained::<C>(state.cache@@,at,n,address)
    }
    fn read_bytes_at(self, at: u64, n: u64, state: &mut Self::State)
        -> (r: Result<Slice<'a>, Error>)
    {
        let ghost before = *state;
        let ghost kept = before.cache@@.keys();
        let ghost in_bounds = at + n <= self.size();
        let ghost miss = in_bounds && n > 0 && cache::misses(kept,kept.len() as int,at,n);
        let ghost exhausted = miss && kept.len() == self.slots.len();
        let load = |io: &mut (D,A), p: u64, count: u64| -> (r: Result<Vec<u8>,ReadFailure>)
            requires exact::compatible(old(io).0,old(io).1), p + count <= u64::MAX,
                p + count <= old(io).0.image().len(),
            ensures exact::exact_effect(*old(io),*final(io),(p,count),r),
        { exact::read_file(&mut io.0,&mut io.1,p,count) };
        let mut pending = None;
        let reply = cache::bytes_at(
            self.length(),at,n,self.slots,&mut pending,&mut state.io,load,&mut state.cache,
        );
        let ghost calls = before.calls@.push((at,n));
        let ghost next_kept = state.cache@@.keys();
        state.calls = Ghost(calls);
        state.error = Ghost(pending);
        let ghost blocks = state.cache@@.blocks;
        let ghost terminal = state.terminal();
        proof {
            assert(calls.drop_last() =~= before.calls@);
            assert(next_kept == history::retained(self.image().len(),calls,pending is Some || exhausted));
            assert(state.terminal() is Some <==> pending is Some || exhausted);
            if miss && !exhausted {
                assert(loaded(self.origin@,before.io,before.cache@@.blocks,None));
                if pending.is_none() {
                    assert(terminal is None);
                    assert(blocks.drop_last() =~= before.cache@@.blocks);
                    assert(cache::interval(blocks.last()) == (at,n));
                    assert(exact::exact_effect(before.io,state.io,(at,n),Ok(blocks.last().1)));
                    assert(loaded(self.origin@,state.io,blocks,None));
                    history::cold_key(kept,at,n);
                    assert(next_kept =~= kept.push((at,n)));
                    broadcast use vstd::seq_lib::lemma_seq_contains_after_push;
                    assert(next_kept.to_set() =~= kept.to_set().insert((at,n)));
                } else {
                    assert(terminal == Some(((at,n),pending)));
                    assert(blocks == before.cache@@.blocks);
                    assert(exact::exact_effect(before.io,state.io,(at,n),Err(pending.unwrap())));
                    assert(loaded(self.origin@,state.io,blocks,terminal));
                }
            }
            assert(pending.is_some() ==> miss && !exhausted);
            assert(pending.is_none() ==> reply.is_ok() == (in_bounds && !exhausted));
            assert(calls.to_set() =~= before.calls@.to_set().insert((at,n)));
        }
        match (reply,pending) {
            (Ok(part),_) => Ok(part),
            (Err(()), Some(e)) => Err(Error::Io(e)),
            (Err(()), None) => Err(Error::Malformed),
        }
    }
}

impl<'a,C,R: Image<'a>,D,A> wire::Views<'a> for FileImage<'a,C,R,D,A> {
    open spec fn rows(bytes: Seq<u8>, count: usize) -> Seq<WireRow> { R::rows(bytes,count) }
    proof fn rows_at(bytes: Seq<u8>, count: usize) { R::rows_at(bytes,count); }
    open spec fn byte_pointer(bytes: Slice<'a>) -> *const u8 { R::byte_pointer(bytes) }
    fn byte_base(bytes: Slice<'a>) -> *const u8 { R::byte_base(bytes) }
    fn borrow_prefix<const WIDTH:usize,const ALIGN:usize>(
        bytes: Slice<'a>,ptr: *const [u8;WIDTH],count:usize,
    ) -> crate::elf_typed_reads::Borrow<'a,WIDTH> { R::borrow_prefix::<WIDTH,ALIGN>(bytes,ptr,count) }
    fn cast_rows(table: crate::elf_typed_reads::Borrow<'a,64>) -> &'a [WireRow] { R::cast_rows(table) }
}

impl<'a,C,R: Image<'a>,D,A> Image<'a> for FileImage<'a,C,R,D,A> {
    closed spec fn accepts(self, fields: ElfHeaderVersion) -> bool { self.source.accepts(fields) }
    fn length(self) -> u64 { self.source.length() }
    fn policy(self, fields: ElfHeaderVersion, before:Ghost<Seq<Request>>,
        visit:&mut Ghost<Option<table_driver::PolicyVisit>>) -> bool {
        self.source.policy(fields,before,visit)
    }
}


// Full storage cannot reject one of the five windows in the admission prefix.
proof fn no_exhaustion<'a,C:Slot,R:Image<'a>,D:exact::Reader,A:exact::Allocator<Placement = C::Placement>>(
    source: &WireTables<FileImage<'a,C,R,D,A>>, state: &FileState<D,A>,
)
    requires source.data.ready(state), wire::trace_law(source,state.calls(),state.terminal()),
    ensures !(state.terminal() matches Some((_,None))),
{
    if state.terminal() matches Some((_,None)) {
        wire::request_bound(source);
        let allowed = wire::requests(source);
        let kept = state.cache@@.keys();
        let calls = state.calls();
        assert forall|key:Request| #[trigger] calls.to_set().contains(key) implies allowed.contains(key) by {
            let i = choose|i:int| 0 <= i < calls.len() && calls[i] == key;
            assert(allowed.contains(calls[i]));
        }
        let (at,n) = calls.last();
        assert(allowed.contains(calls[calls.len()-1]));
        kept.unique_seq_to_set();
        history::cold_key(kept,at,n);
        kept.to_set().lemma_subset_not_in_lt(allowed,(at,n));
    }
}

// Interpret the actual admitted tables before the editor starts its payload effects.
fn edit_file<'a, C: Slot, R: Image<'a>, D: exact::Reader, A: exact::Allocator<Placement = C::Placement>,
    E: sections::Edits<Error = Error>>(
    data: FileImage<'a, C, R, D, A>, state: &mut FileState<D, A>, io: &mut E, name: &[u8],
    visit: &mut Ghost<Option<table_driver::PolicyVisit>>,
) -> (run: (Result<bool,Error>, Ghost<Result<Tables<'a,WireRow>,Error>>))
    requires data.ready(old(state)), old(state).calls@ == Seq::empty(),
        old(state).error@ is None, old(io).image() == data.image(),
        old(io).visits().len() == 0, old(io).payload() is Ready, old(visit)@ is None,
    ensures ({
        let (result, metadata) = run;
        let planned = editor::plan(old(io),name@,metadata@);
        let candidate = candidate(data);
        let h = candidate.observed;
        let v = h.version.version;
        &&& table_driver::refines(table_driver::admission(Initial { data }).0, table_driver::map_ok(metadata@,|t| table_driver::table_values(t)),
            final(state).calls@, final(state).terminal(), |e| wire::read_failure(e))
        &&& final(visit)@ == table_driver::policy_visit(Initial { data },final(state).calls@,final(state).terminal())
        &&& data.ready(final(state)) && !(final(state).terminal() matches Some((_,None)))
        &&& wire::trace_law(&h.source,final(state).calls(),final(state).terminal())
        &&& history::load_requests(final(state).cache@@.keys(),final(state).terminal()).len() <= cache::SLOTS
        &&& final(state).terminal() matches Some((key,_)) ==>
            history::load_requests(final(state).cache@@.keys(),final(state).terminal()).last() == key
        &&& metadata@ matches Ok(t) ==> data.size() >= 64 && supported(candidate.ident) &&
            (v == 1 || v > 1 && data.accepts(h.version)) && wire::from_image(data.image(),h.source.header,data,t)
        &&& sections::edited(old(io),final(io),planned,result)
        &&& metadata@ matches Err(error) ==> result == Err(error) && *final(io) == *old(io)
    }),
{
    let tables = table_driver::admit(Initial { data },state,visit);
    proof {
        let candidate = candidate(data);
        let h = candidate.observed;
        let v = h.version.version;
        wire::request_bound(&h.source);
        if data.size() >= 64 && supported(candidate.ident) && (v == 1 || v > 1 && data.accepts(h.version)) {
            wire::structural_trace(&h.source,h.declared);
            if let Ok(t) = &tables {
                wire::prove_from_image(data,h.source.header,h.declared,t);
            }
        }
        assert(wire::trace_law(&h.source,state.calls(),state.terminal()));
        no_exhaustion(&h.source,state);
    }
    let ghost observed = tables;
    let plan = editor::prepare(&*io,name,tables);
    let result = sections::edit(io,plan);
    (result,Ghost(observed))
}

}
