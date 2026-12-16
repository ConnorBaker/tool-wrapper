//! Refine the version and table driver from the pinned ELF64 header read.

use crate::{
    elf::{self as editor, Fault, Plan, TableValues, Tables},
    elf_exact_read as exact,
    elf_typed_reads::Positioned,
    elf_wire_rows::{LittleEndian, WireRow, layout, native_value, read_value, wire_value},
    elf_wire_tables::{self as wire, Error, Header, ImageData, Slices, Views, WireTables},
    file_bytes::{located, window},
    metadata_cache::{
        self as cache, CacheState, Slice, Slot,
        history::{self, ReadFailure},
    },
    native_artifact::{self as artifact, Artifact, Backing, FileArtifact, Kernel},
    sections,
    slice::{MemoryViews, VecViews},
    staged::{OpenFile, same_descriptor},
    table_driver::{
        self, Declared, ElfHeaderVersion, Identified, PolicyVisit, Rejection, Request, Source,
        Start, Terminal, Trace,
    },
};
use editor::Source as _;
use exact::{Reader as _, pread::Scoped};
use sections::{Edits as _, Payload, Visit};
use std::marker::PhantomData;

use vstd::prelude::*;

// Interpret the wire header as the fields observed through the object API.
macro_rules! candidate_fields {
    ($get:ident, $bytes:expr, $ident:expr, $header_size:expr, $version:expr) => {
        Candidate {
            ident: Ident {
                magic: $get!($ident, magic, 0, u32),
                class: $get!($ident, class, 4, u8),
                data: $get!($ident, data, 5, u8),
                version: $get!($ident, version, 6, u8),
            },
            header: Header {
                e_phoff: $get!($bytes, e_phoff, 32, u64),
                e_shoff: $get!($bytes, e_shoff, 40, u64),
                e_phentsize: $get!($bytes, e_phentsize, 54, u16),
                e_phnum: $get!($bytes, e_phnum, 56, u16),
                e_shentsize: $get!($bytes, e_shentsize, 58, u16),
                e_shnum: $get!($bytes, e_shnum, 60, u16),
                e_shstrndx: $get!($bytes, e_shstrndx, 62, u16),
            },
            header_size: $header_size,
            version: $version,
        }
    };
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
    pub(super) use layout::{ELFCLASS64, ELFDATA2LSB, ELFDATA2MSB, EV_CURRENT};
}

struct Candidate {
    ident: Ident,
    header: Header,
    header_size: u16,
    version: ElfHeaderVersion,
}

impl Candidate {
    fn is_supported(&self) -> (r: bool)
        ensures r == object_identified(self.ident),
    {
        let ident = &self.ident;
        ident.magic == elf::ELFMAG && ident.class == elf::ELFCLASS64 &&
            (ident.data == elf::ELFDATA2LSB || ident.data == elf::ELFDATA2MSB) &&
            ident.version == elf::EV_CURRENT
    }

    spec fn project<R: wire::ImageData>(self, data: R) -> Identified<WireTables<R>> {
        Identified {
            source: WireTables { header:self.header, data },
            declared: Declared {
                file_size: data.size(),
                header_size: self.header_size as u64,
                section_offset: self.header.e_shoff,
                direct_sections: self.header.e_shnum,
                program_offset: self.header.e_phoff,
                program_stride: self.header.e_phentsize,
            },
            version: self.version,
        }
    }
}

spec fn wire_header(raw: Seq<u8>) -> Candidate {
    candidate_fields!(wire_value, raw, raw, wire_value!(raw, 52, u16), header_fields(raw))
}

spec fn candidate<R: wire::ImageData>(data: R) -> Candidate {
    wire_header(data.image().take(64))
}

spec fn object_identified(ident: Ident) -> bool {
    ident.magic == elf::ELFMAG && ident.class == 2 &&
        (ident.data == 1 || ident.data == 2) && ident.version == 1
}

spec fn supported(ident: Ident) -> bool {
    object_identified(ident) && ident.data == 1
}

trait Image<'a>: Slices<'a> {
    spec fn accepts(self, fields: ElfHeaderVersion) -> bool;

    fn length(self) -> (r: u64) ensures r == self.size();

    fn policy(self, fields: ElfHeaderVersion, before:Ghost<Seq<Request>>,
        visit:&mut Ghost<Option<table_driver::PolicyVisit>>) -> (r: bool)
        requires self.size() >= 64, supported(candidate(self).ident),
            fields == candidate(self).version,
            fields.version > 1, old(visit)@ is None, before@ == seq![(0u64,64u64)],
        ensures r == self.accepts(fields),
            final(visit)@ == Some(table_driver::PolicyVisit { fields, accepted:r, before:before@ });
}

spec fn header_fields(bytes:Seq<u8>) -> ElfHeaderVersion {
    ElfHeaderVersion {
        file_type: wire_value!(bytes, 16, u16),
        machine: wire_value!(bytes, 18, u16),
        os_abi: wire_value!(bytes, 7, u8),
        abi_version: wire_value!(bytes, 8, u8),
        version: wire_value!(bytes, 20, u32),
    }
}

fn observed_version(bytes: &[u8]) -> (r: ElfHeaderVersion)
    requires bytes.len() == 64,
    ensures r == header_fields(bytes@),
{
    ElfHeaderVersion {
        file_type: read_value!(bytes, layout::e_type, u16),
        machine: read_value!(bytes, layout::e_machine, u16),
        os_abi: read_value!(bytes, layout::e_ident + layout::os_abi, u8),
        abi_version: read_value!(bytes, layout::e_ident + layout::abi_version, u8),
        version: read_value!(bytes, layout::e_version, u32),
    }
}

// Read the fields named by the pinned object API contract.
fn observed_header(bytes: &[u8]) -> (r: Candidate)
    requires bytes.len() == 64,
    ensures r == wire_header(bytes@),
{
    let version = observed_version(bytes);
    let ident = &bytes[layout::e_ident..];
    assert(ident@ =~= bytes@);
    let header_size = read_value!(bytes, layout::e_ehsize, u16);
    candidate_fields!(native_value, bytes, ident, header_size, version)
}

struct Initial<R> { data: R }

impl<R> Initial<R> {
    fn read_header_at<'a>(&self, at: u64, state: &mut R::State) -> (r: Result<Candidate, Error>)
        where R: Image<'a>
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
        Ok(observed_header(header.bytes.bytes()))
    }
}

spec fn header_reply<T>(expected: Result<T, Error>, actual: Result<T, Error>, terminal: Terminal) -> bool {
    table_driver::refines((expected,seq![(0u64,64u64)]),actual,seq![(0u64,64u64)],terminal,|e| wire::read_failure(e))
}

fn parse<'a, R: Image<'a>>(data: &Initial<R>, state: &mut R::State) -> (r: Result<Candidate, Error>)
    requires data.data.size() >= 64, data.data.ready(old(state)),
        old(state).terminal() is None,
    ensures data.data.ready(final(state)),
        final(state).calls() == old(state).calls().push((0u64,64u64)),
        header_reply({
            let h = candidate(data.data);
            if object_identified(h.ident) { Ok(h) } else { Err(Error::Malformed) }
        }, r, final(state).terminal()),
{
    let header = data.read_header_at(0, state)?;
    if header.is_supported() { Ok(header) } else { Err(Error::Malformed) }
}

// Under the reader contract, the first typed read error is terminal and
// identifies the pending error in the cache.
fn finish_header<T>(parsed: Result<T,Error>, format_error: impl FnOnce() -> Error) -> (r: Result<T,Error>)
    requires parsed matches Err(error) && wire::read_failure(error) is None ==> format_error.requires(()),
    ensures match parsed {
        Err(error) => if wire::read_failure(error) is Some { r == Err(error) }
            else { r matches Err(other) && format_error.ensures((),other) },
        Ok(value) => r == Ok(value),
    },
{
    let pending = match &parsed { Err(Error::Io(error)) => Some(Error::Io(*error)), _ => None };
    cache::finish(pending,parsed,format_error)
}

impl<'a, R: Image<'a>> Start<'a> for Initial<R> {
    type Error = Error;
    type Observed = WireTables<R>;

    closed spec fn ready(&self, state: &R::State) -> bool {
        candidate(self.data).project(self.data).source.ready(state)
    }
    closed spec fn size(&self) -> u64 { self.data.size() }
    closed spec fn identified(&self) -> Result<Identified<Self::Observed>, Error> {
        if supported(candidate(self.data).ident) { Ok(candidate(self.data).project(self.data)) }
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
        let observed = finish_header(parse(self,state),
            || -> (r:Error) ensures r == Error::Identification, { Error::Identification })?;
        if observed.ident.data == elf::ELFDATA2LSB {
            Ok(Identified {
                source: WireTables { header:observed.header, data:self.data },
                declared: Declared {
                    file_size: self.data.length(),
                    header_size: observed.header_size as u64,
                    section_offset: observed.header.e_shoff,
                    direct_sections: observed.header.e_shnum,
                    program_offset: observed.header.e_phoff,
                    program_stride: observed.header.e_phentsize,
                },
                version: observed.version,
            })
        } else {
            Err(Error::Identification)
        }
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

trait Versions: Copy {
    spec fn accepts(self, fields: ElfHeaderVersion) -> bool;
    fn call(self, fields: ElfHeaderVersion) -> (r: bool)
        ensures r == self.accepts(fields);
}

struct FileImage<'a, C, V, D, A, P> {
    slots: &'a [C],
    size: u64,
    origin: Ghost<(D, A)>,
    policy: P,
    views: PhantomData<V>,
}

impl<C,V,D,A,P:Copy> Copy for FileImage<'_,C,V,D,A,P> {}
impl<C,V,D,A,P:Copy> Clone for FileImage<'_,C,V,D,A,P> {
    fn clone(&self) -> Self { *self }
}

impl<C,V,D:exact::Reader,A,P:Copy> wire::ImageData for FileImage<'_,C,V,D,A,P> {
    closed spec fn image(self) -> Seq<u8> { self.origin@.0.image() }
    closed spec fn size(self) -> u64 { self.size }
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

// Include every metadata load, even a failed last request, in the
// descriptor history that the next payload or caller operation inherits.
proof fn loaded_retains<K:Kernel,A:exact::Allocator>(
    origin:(Scoped<K>,A), current:(Scoped<K>,A), blocks:Seq<cache::Retained>, failed:Terminal,
)
    requires loaded(origin,current,blocks,failed),
    ensures artifact::retains(&origin.0.0,&current.0.0),
        origin.1.reservations().is_prefix_of(current.1.reservations()),
        artifact::readable(origin.0.0,current.0.0) && artifact::reserved(origin.1,current.1)
            ==> (failed matches Some((key,Some(e))) ==> key.1 > usize::MAX && e == ReadFailure::AddressRange),
    decreases blocks.len(), if failed matches Some((_,Some(_))) { 1int } else { 0int },
{
    let (request,result,earlier) = if let Some((request,Some(error))) = failed {
        (request,Err(error),blocks)
    } else if blocks.len() > 0 {
        (cache::interval(blocks.last()),Ok(blocks.last().1),blocks.drop_last())
    } else { return; };
    let prior = choose|prior:(Scoped<K>,A)| loaded(origin,prior,earlier,None) &&
        #[trigger] exact::exact_effect(prior,current,request,result);
    loaded_retains(origin,prior,earlier,None);
    if artifact::readable(origin.0.0,current.0.0) && artifact::reserved(origin.1,current.1) {
        artifact::snapshot_progress(prior,current,request,result);
    }
    prior.0.0.live();
    current.0.0.live();
}

impl<'a,C:Slot,V:Views<'a>,D:exact::Reader,A:exact::Allocator<Placement = C::Placement>,P:Versions> Slices<'a> for FileImage<'a,C,V,D,A,P> {
    type View = V;
    type State = FileState<D,A>;

    closed spec fn ready(self, state: &Self::State) -> bool {
        let cache = state.cache@@;
        let loads = history::load_requests(cache.keys(),state.terminal());
        &&& self.size() == self.image().len()
        &&& self.image() == state.io.0.image()
        &&& state.io.0.descriptor_frame() == self.origin@.0.descriptor_frame()
        &&& state.io.0.descriptor() == self.origin@.0.descriptor()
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
    closed spec fn borrowed(self, state: &Self::State, at:u64, n:u64, ptr:*const u8) -> bool {
        n == 0 || cache::retained::<C>(state.cache@@,at,n,ptr)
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
        // Cache::with_pending passes the option moved from its private Cell to
        // this production driver and restores it on return. The table methods
        // modeled here stop on their first terminal read.
        let mut pending = None;
        let reply = cache::bytes_at(self.length(),at,n,self.slots,&mut pending,
            &mut state.io,load,&mut state.cache);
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

impl<'a,C:Slot,V:Views<'a>,D:exact::Reader,A:exact::Allocator<Placement=C::Placement>,P:Versions> Image<'a> for FileImage<'a,C,V,D,A,P> {
    closed spec fn accepts(self, fields: ElfHeaderVersion) -> bool { self.policy.accepts(fields) }
    fn length(self) -> u64 { self.size }
    fn policy(self, fields: ElfHeaderVersion, before:Ghost<Seq<Request>>,
        visit:&mut Ghost<Option<PolicyVisit>>) -> bool {
        let accepted = self.policy.call(fields);
        *visit = Ghost(Some(PolicyVisit { fields,accepted,before:before@ }));
        accepted
    }
}

fn memory_window<'a,V:MemoryViews<'a>>(region:Slice<'a>, start:u64, offset:u64, len:u64)
    -> (r:Option<Slice<'a>>)
    ensures r.is_some() == (start <= offset && offset + len <= start + region@.len()),
        r matches Some(bytes) ==> bytes@ == region@.subrange(offset-start,offset-start+len)
            && cache::displaced(bytes.pointer(),region.pointer(),offset-start),
{
    let range = window(region.len(),start,offset,len)?;
    Some(V::subslice(region,range))
}

struct MemoryTrace(Ghost<Seq<Request>>);
impl Trace for MemoryTrace {
    closed spec fn calls(&self) -> Seq<Request> { self.0@ }
    open spec fn terminal(&self) -> Terminal { None }
}

struct MemoryImage<'a,V,P> { bytes:Slice<'a>, policy:P, views:PhantomData<V> }
impl<V,P:Copy> Copy for MemoryImage<'_,V,P> {}
impl<V,P:Copy> Clone for MemoryImage<'_,V,P> {
    fn clone(&self) -> Self { *self }
}
impl<V,P:Copy> ImageData for MemoryImage<'_,V,P> {
    closed spec fn image(self) -> Seq<u8> { self.bytes@ }
    closed spec fn size(self) -> u64 { self.bytes@.len() as u64 }
}
impl<'a,V:Views<'a>,P:Versions> Slices<'a> for MemoryImage<'a,V,P> {
    type View = V;
    type State = MemoryTrace;
    open spec fn ready(self, state:&Self::State) -> bool { self.image().len() <= u64::MAX }
    closed spec fn borrowed(self,state:&Self::State,at:u64,len:u64,ptr:*const u8) -> bool {
        cache::displaced(ptr,self.bytes.pointer(),at as int)
    }
    fn read_bytes_at(self, at:u64, n:u64, state:&mut Self::State) -> (r:Result<Slice<'a>,Error>) {
        let bytes = self.bytes;
        let reply = memory_window::<V>(bytes,0,at,n).ok_or(Error::Malformed);
        state.0 = Ghost(state.calls().push((at,n)));
        reply
    }
}
impl<'a,V:Views<'a>,P:Versions> Image<'a> for MemoryImage<'a,V,P> {
    closed spec fn accepts(self, fields:ElfHeaderVersion) -> bool { self.policy.accepts(fields) }
    fn length(self) -> u64 { self.bytes.len() as u64 }
    fn policy(self, fields:ElfHeaderVersion, before:Ghost<Seq<Request>>,
        visit:&mut Ghost<Option<PolicyVisit>>) -> bool {
        let accepted = self.policy.call(fields);
        *visit = Ghost(Some(PolicyVisit { fields,accepted,before:before@ }));
        accepted
    }
}

// Full storage cannot reject one of the four windows in the admission prefix.
proof fn no_exhaustion<'a,C:Slot,V:Views<'a>,D:exact::Reader,A:exact::Allocator<Placement = C::Placement>,P:Versions>(
    source: &WireTables<FileImage<'a,C,V,D,A,P>>, state: &FileState<D,A>,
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

spec fn metadata(image:Seq<u8>, policy:spec_fn(ElfHeaderVersion)->bool) -> Result<TableValues<WireRow>,Error> {
    let h = wire_header(image.take(64));
    let v = h.version.version;
    if image.len() < 64 { Err(Error::Malformed) }
    else if !supported(h.ident) { Err(Error::Identification) }
    else if v == 0 { Err(Error::Malformed) }
    else if v > 1 && !policy(h.version) { Err(Error::UnsupportedVersion) }
    else { wire::layout(h.header,&image,h.header_size as u64) }
}

spec fn admission_result(image:Seq<u8>, policy:spec_fn(ElfHeaderVersion)->bool,
    terminal:Terminal, result:Result<TableValues<WireRow>,Error>,
) -> bool {
    if terminal is None { result == metadata(image,policy) } else { result is Err }
}

// Interpret the actual admitted tables before the editor starts its payload effects.
fn admit_image<'a,R:Image<'a>>(data:R, state:&mut R::State, visit:&mut Ghost<Option<PolicyVisit>>)
    -> (metadata:Result<Tables<'a,WireRow>,Error>)
    requires data.ready(old(state)), data.size() == data.image().len(), old(state).calls() == Seq::empty(),
        old(state).terminal() is None, old(visit)@ is None,
    ensures
        table_driver::refines(table_driver::admission(Initial { data }).0,
            editor::values(metadata),
            final(state).calls(), final(state).terminal(), |e| wire::read_failure(e)),
        final(visit)@ == table_driver::policy_visit(Initial { data },final(state).calls(),final(state).terminal()),
        data.ready(final(state)),
        wire::trace_law(&candidate(data).project(data).source,final(state).calls(),final(state).terminal()),
        admission_result(data.image(),|f| data.accepts(f),final(state).terminal(),
            editor::values(metadata)),
{
    let tables = table_driver::admit(Initial { data },state,visit);
    proof {
        let candidate = candidate(data);
        let h = candidate.project(data);
        let v = h.version.version;
        wire::request_bound(&h.source);
        if data.size() >= 64 && supported(candidate.ident) && (v == 1 || v > 1 && data.accepts(h.version)) {
            wire::structural_trace(&h.source,h.declared);
            wire::inspection_law(&h.source,h.declared);
        }
        assert(wire::trace_law(&h.source,state.calls(),state.terminal()));
    }
    tables
}


trait Reservations {
    type Error;
    spec fn budget<T>(&self) -> nat;
    fn try_reserve<T>(&self, items:&mut Vec<T>, count:usize) -> (r:Result<(),Self::Error>)
        requires count == 1,
        ensures final(items)@ == old(items)@, (r is Ok) == (old(items).len() < self.budget::<T>());
}

struct MetadataRun<K:Kernel,A> {
    before: (Scoped<K>,A),
    after: (Scoped<K>,A),
    retained: Seq<cache::Retained>,
    requests: Seq<Request>,
    terminal: Terminal,
    version: Option<PolicyVisit>,
    observed: Result<TableValues<WireRow>,Error>,
    planned: Result<Seq<(u64,u64)>,Error>,
}

struct MemoryRun {
    request: table_driver::Observation<TableValues<WireRow>,Error>,
    planned: Result<Seq<(u64,u64)>,Error>,
    version: Option<PolicyVisit>,
}

enum Admission<K> { File(K, K, Result<(),artifact::Error>), Memory }
enum Metadata<K:Kernel,A> { File(MetadataRun<K,A>), Memory(MemoryRun,A) }
type Entry<K,A> = (Option<Admission<K>>, Option<Metadata<K,A>>);
type Rewrites = Seq<crate::rewrite::Operation<artifact::Error>>;

// A file's metadata endpoint is the initial payload state. A borrowed
// slice uses only the allocator. Each payload read consumes a reservation.
type State<K,A> = (Option<K>,A);

// Conditions on the actual calls from metadata completion to the last
// payload effect. The count of reads, writes and callbacks remains open.
spec fn advancing<K:Kernel,A:exact::Allocator>(start:State<K,A>,end:State<K,A>) -> bool {
    &&& artifact::reserved(start.1,end.1)
    &&& match (start.0,end.0) {
        (Some(a),Some(b)) => artifact::readable(a,b) && artifact::writable(a,b),
        (None,None) => true,
        _ => false,
    }
}

spec fn delivered(r:Result<Vec<u8>,Error>) -> Result<Seq<u8>,Error> {
    match r { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) }
}

spec fn loaded_payload<K:Kernel,A:exact::Allocator>(
    before:State<K,A>, after:State<K,A>, at:u64, size:u64, r:Result<Seq<u8>,Error>,
) -> bool {
    match (before.0,after.0) {
        (Some(open),Some(end)) => exists|raw:Result<Vec<u8>,exact::Error>|
            #[trigger] exact::exact_effect((Scoped(open),before.1),(Scoped(end),after.1),(at,size),raw)
            && r == match raw { Ok(bytes) => Ok(bytes@), Err(e) => Err(Error::Native(artifact::read_error(e))) },
        (None,None) => {
            let event = after.1.reservations().last();
            &&& after.1.reservations() == before.1.reservations().push(event)
            &&& event.0 == size
            &&& after.1.permitted_reservations() == before.1.permitted_reservations()
            &&& after.1.permitted_reservations().contains(after.1.reservations())
            &&& match r { Ok(bytes) => event.1 is Some && bytes.len() == size,
                Err(e) => event.1 is None && e == Error::Reserve }
        },
        _ => false,
    }
}

spec fn stored_payload<K:Kernel,A:exact::Allocator>(
    before:State<K,A>, after:State<K,A>, v:Visit, r:Result<(),Error>,
) -> bool {
    &&& before.1 == after.1 && v.selected
    &&& match (before.0,after.0) {
        (Some(open),Some(end)) => match r {
            Ok(()) => artifact::write_attempt(open,end,v.offset,v.after,Ok(())),
            Err(Error::Native(e)) => artifact::write_attempt(open,end,v.offset,v.after,Err(e)),
            _ => false,
        },
        (None,None) => r is Ok,
        _ => false,
    }
}

spec fn transfer<K:Kernel,A:exact::Allocator>(
    before:State<K,A>, end:State<K,A>, visits:Seq<Visit>, stage:Payload<Error>,
) -> bool {
    match stage {
        Payload::Read(at,data) => loaded_payload(before,end,at,data.len() as u64,Ok(data)),
        Payload::ReadFailed(at,n,e) => loaded_payload(before,end,at,n,Err(e)),
        Payload::WriteFailed(e) => stored_payload(before,end,visits.last(),Err(e)),
        Payload::Ready => stored_payload(before,end,visits.last(),Ok(())),
        _ => false,
    }
}

// Interpret the existing visits and one pending operation on contiguous
// states. A failed transfer is the final observation of that prefix.
spec fn effects<K:Kernel,A:exact::Allocator>(
    initial:State<K,A>, end:State<K,A>, visits:Seq<Visit>, stage:Payload<Error>,
) -> bool
    decreases visits.len(), match stage { Payload::Read(_,_) | Payload::ReadFailed(_,_,_) => 2int,
        Payload::AwaitingWrite => 0int, _ => 1int },
{
    let v = visits.last();
    match stage {
        Payload::Ready if visits.len()==0 => initial == end,
        Payload::Ready if !v.selected => effects(initial,end,visits.drop_last(),Payload::Read(v.offset,v.before)),
        Payload::AwaitingWrite => visits.len()>0 && v.selected &&
            effects(initial,end,visits.drop_last(),Payload::Read(v.offset,v.before)),
        _ => exists|before:State<K,A>| #[trigger] transfer(before,end,visits,stage) &&
            effects(initial,before,visits,if stage is Read || stage is ReadFailed {
                Payload::Ready
            } else { Payload::AwaitingWrite }),
    }
}

struct SectionEditor<'f,K:Kernel,A:exact::Allocator,F,B> {
    output: Option<Artifact<'f,K,A>>,
    buffer_allocator: Option<A>,
    update: F,
    allocation: B,
    entry: Ghost<Entry<K,A>>,
    payload: Ghost<Payload<Error>>,
    visits: Ghost<Seq<Visit>>,
}

impl<'f,K:Kernel,A:exact::Allocator,F,B> SectionEditor<'f,K,A,F,B> {
    spec fn admitted(&self) -> bool {
        self.output matches Some(a) && a.ready() &&
            (a.memory() ==> (self.buffer_allocator matches Some(alloc)
                && alloc.permitted_reservations().contains(alloc.reservations())))
    }

    spec fn file_ready(&self) -> bool { self.admitted() && self.output.unwrap() is File }

    spec fn current(&self) -> FileArtifact<K,A>
        recommends self.file_ready(),
    { self.output.unwrap().file_case() }

    spec fn rewrites(&self) -> Rewrites {
        if self.file_ready() { self.current().file.operations@ } else { Seq::empty() }
    }

    spec fn state(&self) -> State<K,A> {
        if self.file_ready() { (Some(self.current().file.kernel),self.current().file.allocator) }
        else { (None,self.buffer_allocator.unwrap()) }
    }

    spec fn origin(&self) -> State<K,A> {
        match self.entry@.1.unwrap() {
            Metadata::File(run) => (Some(run.after.0.0),run.after.1),
            Metadata::Memory(_,allocator) => (None,allocator),
        }
    }

    fn check_edit_mode(&mut self) -> (r: Result<(),Error>)
        requires old(self).admitted(), old(self).entry@.0 is None,
        ensures final(self).admitted(), final(self).allocation == old(self).allocation,
            final(self).rewrites() == old(self).rewrites(),
            old(self).file_ready() ==> artifact::retains(&old(self).current().file.kernel,&final(self).current().file.kernel),
            final(self).output.unwrap().descriptor() == old(self).output.unwrap().descriptor(),
            final(self).output.unwrap().image() == old(self).output.unwrap().image(),
            final(self).output.unwrap().buffered() == old(self).output.unwrap().buffered(),
            final(self).payload == old(self).payload, final(self).visits == old(self).visits, final(self).update == old(self).update,
            final(self).buffer_allocator == old(self).buffer_allocator,
            final(self).entry@.1 == old(self).entry@.1,
            if old(self).file_ready() {
                &&& final(self).file_ready()
                &&& final(self).current().file.allocator == old(self).current().file.allocator
                &&& final(self).entry@.0 matches Some(Admission::File(before,after,raw))
                    && before == old(self).current().file.kernel
                    && after == final(self).current().file.kernel && artifact::flag_event(before,after,raw)
                    && r == (match raw { Ok(()) => Ok(()), Err(e) => Err(Error::Native(e)) })
            } else {
                r == Ok(()) && final(self).entry@.0 == Some(Admission::Memory)
                    && final(self).output == old(self).output
            },
    {
        let ghost prior = self.output.unwrap();
        let raw = self.output.as_mut().unwrap().check_edit_mode();
        let ghost mode = match (prior,self.output.unwrap()) {
            (Artifact::File(before),Artifact::File(after)) => Admission::File(before.file.kernel,after.file.kernel,raw),
            _ => Admission::Memory,
        };
        self.entry = Ghost((Some(mode), self.entry@.1));
        raw.map_err(native_error)
    }

    fn read_owned(&mut self, offset:u64, size:u64) -> (r:Result<Vec<u8>,Error>)
        requires old(self).admitted(), offset + size <= old(self).output.unwrap().image().len(),
        ensures loaded_payload(old(self).state(),final(self).state(),offset,size,delivered(r)),
            old(self).state().1.reservations().is_prefix_of(final(self).state().1.reservations()),
            size <= usize::MAX && advancing(old(self).state(),final(self).state()) ==> r is Ok,
            final(self).admitted(), final(self).entry == old(self).entry,
            final(self).payload == old(self).payload, final(self).visits == old(self).visits, final(self).update == old(self).update,
            final(self).rewrites() == old(self).rewrites(),
            old(self).file_ready() ==> artifact::retains(&old(self).current().file.kernel,&final(self).current().file.kernel),
            final(self).output.unwrap().descriptor() == old(self).output.unwrap().descriptor(),
            final(self).output.unwrap().image() == old(self).output.unwrap().image(),
            final(self).output.unwrap().buffered() == old(self).output.unwrap().buffered(),
            r matches Ok(data) ==> data@ == old(self).output.unwrap().image().subrange(offset as int,offset+size),
            old(self).output.unwrap().memory() && r is Err ==> r == Err(Error::Reserve),
    {
        let output = self.output.as_mut().unwrap();
        let raw = output.read(&mut self.buffer_allocator,offset,size);
        if let Artifact::Bytes(_) = output {
            proof {
                let i = old(self).state().1.reservations().len() as int;
                let log = self.state().1.reservations();
                assert(log.last() == log[i]);
            }
            raw.map_err(buffer_error)
        } else {
            let r = raw.map_err(native_error);
            proof {
                let start = old(self).state();
                let end = self.state();
                let v = choose|v:Result<Vec<u8>,exact::Error>|
                    #[trigger] exact::exact_effect((Scoped(start.0.unwrap()),start.1),
                        (Scoped(end.0.unwrap()),end.1),(offset,size),v)
                    && artifact::read_result(v) == raw;
                assert(delivered(r) == match v {
                    Ok(bytes) => Ok(bytes@), Err(e) => Err(Error::Native(artifact::read_error(e))),
                });
            }
            r
        }
    }

}

fn native_error(error: artifact::Error) -> (r: Error)
    ensures r == Error::Native(error),
{ Error::Native(error) }

fn buffer_error(error:artifact::Error) -> (r:Error)
    ensures r == if error == artifact::Error::Allocation { Error::Reserve } else { Error::Native(error) },
{
    match error { artifact::Error::Allocation => Error::Reserve, e => Error::Native(e) }
}

fn allocation_error<E>(_:E) -> (r: Error) ensures r == Error::Reserve
{ Error::Reserve }

impl<K:Kernel,A:exact::Allocator,F,B:Reservations> editor::Source for SectionEditor<'_,K,A,F,B> {
    type Error = Error;
    closed spec fn ready(&self) -> bool { self.admitted() }
    closed spec fn image(&self) -> Seq<u8> {
        match self.output { Some(output) => output.image(), None => Seq::empty() }
    }
    closed spec fn diagnostic(fault:Fault) -> Error {
        match fault { Fault::Malformed => Error::Malformed, Fault::Compressed => Error::CompressedSection }
    }
    closed spec fn allocation_error() -> Error { Error::Reserve }
    closed spec fn budget<T>(&self) -> nat { self.allocation.budget::<T>() }

    fn size(&self) -> u64 {
        match &self.output {
            Some(output) => output.admitted_size(),
            None => 0,
        }
    }
    fn error(&self, fault:Fault) -> Error {
        match fault {
            Fault::Malformed => Error::Malformed,
            Fault::Compressed => Error::CompressedSection,
        }
    }
    fn reserve<T>(&self, items:&mut Vec<T>) -> Result<(),Error> { self.allocation.try_reserve(items,1).map_err(allocation_error) }
}

impl<K:Kernel,A:exact::Allocator,F:FnMut(&mut [u8])->bool,B:Reservations> sections::Edits for SectionEditor<'_,K,A,F,B> {
    type Entry = (Entry<K,A>,Rewrites);
    type Callback = F;
    closed spec fn callback(&self) -> F { self.update }
    closed spec fn entry(&self) -> Self::Entry { (self.entry@,self.rewrites()) }
    closed spec fn descriptor(&self) -> Option<(u32,int,int,bool)> { self.output.unwrap().descriptor() }
    closed spec fn buffered(&self) -> bool { self.output.unwrap().buffered() }
    closed spec fn witnessed(&self) -> bool {
        let first = self.origin();
        let last = self.state();
        &&& self.entry@.1 is Some && effects(first,last,self.visits@,self.payload@)
        &&& first.1.reservations().is_prefix_of(last.1.reservations())
        &&& match (first.0,last.0) {
            (Some(a),Some(b)) => artifact::retains(&a,&b),
            (None,None) => true,
            _ => false,
        }
        &&& self.file_ready() ==> (self.entry@.0 matches Some(Admission::File(open,_,_))
            && artifact::retains(&open,&self.current().file.kernel))
    }
    closed spec fn advancing(&self) -> bool { advancing(self.origin(),self.state()) }
    closed spec fn payload(&self) -> Payload<Error> { self.payload@ }
    closed spec fn visits(&self) -> Seq<Visit> { self.visits@ }

    fn read(&mut self, offset:u64, size:u64) -> (r:Result<Vec<u8>,Error>) {
        let r = self.read_owned(offset,size);
        self.payload = Ghost(match &r {
            Ok(data) => Payload::Read(offset,data@),
            Err(e) => Payload::ReadFailed(offset,size,*e),
        });
        proof {
            assert(transfer(old(self).state(),self.state(),self.visits@,self.payload@));
            assert(advancing(self.origin(),self.state()) ==> advancing(old(self).state(),self.state()));
        }
        r
    }

    fn update(&mut self, bytes:&mut [u8]) -> (r:bool) {
        let ghost prior = bytes@;
        let r = crate::invoke::one(&mut self.update,bytes);
        self.visits = Ghost(self.visits@.push(Visit {
            offset: old(self).payload@->Read_0, before: prior, after: bytes@, selected:r,
        }));
        proof { assert(self.visits@.drop_last() =~= old(self).visits@); }
        self.payload = Ghost(if r { Payload::AwaitingWrite } else { Payload::Ready });
        r
    }

    fn write(&mut self, offset:u64, bytes:&[u8]) -> (r:Result<(),Error>) {
        let r = self.output.as_mut().unwrap().write(offset,bytes).map_err(native_error);
        self.payload = Ghost(match r { Ok(()) => Payload::Ready, Err(e) => Payload::WriteFailed(e) });
        proof {
            assert(transfer(old(self).state(),self.state(),self.visits@,self.payload@));
            assert(advancing(self.origin(),self.state()) ==> advancing(old(self).state(),self.state()));
        }
        r
    }
}


spec fn version_visit<P:Versions>(image:Seq<u8>, policy:P, calls:Seq<Request>, terminal:Terminal) -> Option<PolicyVisit> {
    let header = wire_header(image.take(64));
    let fields = header.version;
    if image.len() >= 64 && supported(header.ident) && fields.version > 1 &&
        !(calls.len() == 1 && terminal is Some) {
        Some(PolicyVisit { fields, accepted:policy.accepts(fields), before:seq![(0u64,64u64)] })
    } else { None }
}

// The reader witness is tied to the starting descriptor image and the
// actual version policy. Its live cache slots need not escape admission.
spec fn metadata_run<'a,C:Slot<Placement=A::Placement>,V:Views<'a>,K:Kernel,A:exact::Allocator,P:Versions>(
    run:MetadataRun<K,A>, policy:P,
) -> bool {
    let keys = run.retained.map_values(|p:cache::Retained| cache::interval(p));
    &&& run.after.0.descriptor_frame() == run.before.0.descriptor_frame()
    &&& run.after.0.descriptor() == run.before.0.descriptor()
    &&& keys == history::retained(run.before.0.image().len(),run.requests,run.terminal is Some)
    &&& run.after.0.image() == run.before.0.image()
    &&& loaded(run.before,run.after,run.retained,run.terminal)
    &&& artifact::retains(&run.before.0.0,&run.after.0.0)
    &&& run.before.1.reservations().is_prefix_of(run.after.1.reservations())
    &&& exists|data:FileImage<'a,C,V,Scoped<K>,A,P>|
        data.origin@ == run.before && data.size() == run.before.0.image().len() && data.policy == policy
        && #[trigger] observed_tables(data,run)
    &&& admission_result(run.before.0.image(),|f| policy.accepts(f),run.terminal,run.observed)
    &&& !(run.terminal matches Some((_,None)))
    &&& artifact::readable(run.before.0.0,run.after.0.0) && artifact::reserved(run.before.1,run.after.1)
        ==> run.terminal is None ||
            (run.terminal matches Some((key,Some(ReadFailure::AddressRange))) && key.1 > usize::MAX)
    &&& run.terminal matches Some((_,Some(e))) ==> run.planned == Err(Error::Io(e))
    &&& history::load_requests(keys,run.terminal).len() <= cache::SLOTS
}

spec fn observed_tables<'a,C:Slot<Placement=A::Placement>,V:Views<'a>,K:Kernel,A:exact::Allocator,P:Versions>(
    data:FileImage<'a,C,V,Scoped<K>,A,P>, run:MetadataRun<K,A>,
) -> bool {
    let expected = table_driver::admission(Initial { data }).0;
    &&& table_driver::refines(expected,run.observed,run.requests,run.terminal,|e| wire::read_failure(e))
    &&& run.version == table_driver::policy_visit(Initial { data },run.requests,run.terminal)
}

spec fn memory_run<'a,V:Views<'a>,P:Versions,K:Kernel,A:exact::Allocator>(
    input:Option<Artifact<'_,K,A>>, policy:P, run:MemoryRun,
) -> bool {
    input matches Some(Artifact::Bytes(bytes)) && {
        &&& run.version == version_visit(bytes@,policy,run.request.1,None)
        &&& admission_result(bytes@,|f| policy.accepts(f),None,run.request.0)
        &&& exists|data:MemoryImage<'a,V,P>| data.image() == bytes@ && data.policy == policy
            && data.bytes.pointer() == V::destination(bytes)
            && #[trigger] table_driver::admission(Initial { data }) == (run.request,run.version)
    }
}

fn prepare_artifact<'cache,C:Slot<Placement=A::Placement>,V:for<'a> Views<'a>,K:Kernel,A:exact::Allocator,
    F:FnMut(&mut [u8])->bool,B:Reservations,P:Versions>(
    io: &mut SectionEditor<'_,K,A,F,B>, name:&[u8], accept_additional_version: P,
    slot_storage: &'cache [C], cache_state: Tracked<CacheState>,
) -> (plan:Result<Plan,Error>)
    requires old(io).admitted(), old(io).entry@.1 is None,
        slot_storage.len() == cache::SLOTS, cache::owns(slot_storage@,cache_state@@),
        cache_state@@.image == old(io).image(), cache_state@@.blocks.len() == 0,
    ensures
        final(io).admitted(), final(io).image() == old(io).image(),
        final(io).rewrites() == old(io).rewrites(),
        final(io).descriptor() == old(io).descriptor(), final(io).buffered() == old(io).buffered(),
        final(io).buffer_allocator == old(io).buffer_allocator,
        final(io).visits == old(io).visits, final(io).update == old(io).update, final(io).payload == old(io).payload,
        final(io).entry@.0 == old(io).entry@.0,
        if old(io).file_ready() {
            &&& final(io).file_ready()
            &&& artifact::retains(&old(io).current().file.kernel,&final(io).current().file.kernel)
            &&& final(io).entry@.1 matches Some(Metadata::File(run))
            && metadata_run::<C,V,K,A,P>(run,accept_additional_version)
            && editor::prepared(old(io),name@,run.observed,run.planned)
            && run.before == (Scoped(old(io).current().file.kernel),old(io).current().file.allocator)
            && run.before.0.image() == old(io).image()
            && run.after == (Scoped(final(io).current().file.kernel),final(io).current().file.allocator)
            && editor::meaning(plan) == run.planned
        } else {
            &&& final(io).output == old(io).output
            &&& final(io).entry@.1 matches Some(Metadata::Memory(run,allocator))
            && allocator == old(io).buffer_allocator.unwrap()
            && memory_run::<V,P,K,A>(old(io).output,accept_additional_version,run)
            && editor::prepared(old(io),name@,run.request.0,run.planned)
            && editor::meaning(plan) == run.planned
        },
        plan matches Ok(p) ==> editor::fits(p@,old(io).image().len()) && editor::disjoint(p@),
{
    if let Artifact::Bytes(bytes) = io.output.as_ref().unwrap() {
        let data = MemoryImage::<V,P> { bytes:V::input(bytes), policy:accept_additional_version, views:PhantomData };
        let mut state = MemoryTrace(Ghost(Seq::empty()));
        let mut version = Ghost(None);
        proof {
            assert(bytes@.len() == bytes.len());
            assert(data.size() == data.image().len());
            assert(data.ready(&state));
        }
        let tables = admit_image(data,&mut state,&mut version);
        let ghost request = table_driver::admission(Initial { data }).0;
        let plan = editor::prepare(&*io,name,tables);
        io.entry = Ghost((io.entry@.0,Some(Metadata::Memory(MemoryRun {
            request, planned:editor::meaning(plan), version:version@,
        },io.buffer_allocator.unwrap()))));
        return plan;
    }

    let artifact = io.output.take().unwrap();
    let Artifact::File(FileArtifact { file:Backing {kernel,allocator,operations}, size }) = artifact else {
        return Err(Error::Malformed);
    };
    let origin = Ghost((Scoped(kernel),allocator));
    let mut state = FileState {
        io: (Scoped(kernel),allocator), cache:cache_state, calls:Ghost(Seq::empty()), error:Ghost(None),
    };
    let data = FileImage::<C,V,Scoped<K>,A,P> {
        slots:slot_storage, size, origin, policy:accept_additional_version, views:PhantomData,
    };
    proof {
        kernel.live();
        assert(exact::compatible(state.io.0,state.io.1));
        assert(state.io == origin@);
        assert(data.size() == data.image().len());
        let kept = state.cache@@;
        assert(kept.keys() =~= Seq::empty());
        assert(kept.keys().to_set() =~= Set::empty());
        assert(state.terminal() is None);
        assert(history::retained(data.image().len(),state.calls@,false) =~= Seq::empty());
        assert(loaded(origin@,state.io,kept.blocks,None));
        assert(data.ready(&state));
    }
    let mut version = Ghost(None);
    let tables = admit_image(data,&mut state,&mut version);
    proof { no_exhaustion(&candidate(data).project(data).source,&state); }
    let ghost observed = editor::values(tables);
    let ghost terminal = state.terminal();
    let ghost endpoint = state.io;
    let ghost blocks = state.cache@@.blocks;
    let (Scoped(kernel), allocator) = state.io;
    proof {
        kernel.live();
        assert(endpoint.0.image() == origin@.0.image());
        loaded_retains(origin@,endpoint,blocks,terminal);
    }
    io.output = Some(Artifact::File(FileArtifact { file:Backing { kernel,allocator,operations }, size }));
    let plan = editor::prepare(&*io,name,tables);
    let ghost run = MetadataRun {
        before:origin@, after:endpoint, retained:blocks, requests:state.calls@, terminal,
        version:version@, observed, planned:editor::meaning(plan),
    };
    proof { assert(observed_tables(data,run)); }
    io.entry = Ghost((io.entry@.0,Some(Metadata::File(run))));
    plan
}

#[verifier::prophetic]
spec fn finished<'a,C:Slot<Placement=A::Placement>,V:Views<'a>,
    K:Kernel,A:exact::Allocator,F:FnMut(&mut [u8])->bool,B:Reservations,P:Versions>(
    before:&SectionEditor<'_,K,A,F,B>, after:&SectionEditor<'_,K,A,F,B>, name:Seq<u8>, policy:P, r:Result<bool,Error>,
) -> bool {
    &&& sections::callbacks(before.update,after.update,after.visits())
    &&& after.admitted() && after.descriptor() == before.descriptor()
    &&& after.buffered() == before.buffered() && after.rewrites() == before.rewrites()
    &&& if !before.file_ready() {
        &&& after.entry@.0 == Some(Admission::Memory)
        &&& after.entry@.1 matches Some(Metadata::Memory(run,allocator))
            && allocator == before.buffer_allocator.unwrap()
            && memory_run::<V,P,K,A>(before.output,policy,run)
            && editor::prepared(before,name,run.request.0,run.planned)
            && sections::edited(before,after,run.planned,r)
            && (run.planned is Err ==> after.buffer_allocator == before.buffer_allocator)
    } else {
        &&& after.file_ready()
        &&& artifact::retains(&before.current().file.kernel,&after.current().file.kernel)
        &&& after.entry@.0 matches Some(Admission::File(open,checked,gate))
        && open == before.current().file.kernel && artifact::flag_event(open,checked,gate) && artifact::retains(&open,&checked)
        && match gate {
            Err(e) => r == Err(Error::Native(e)) && after.entry@.1 is None
                && after.image() == before.image() && after.visits() == before.visits()
                && after.current().file.kernel == checked && after.current().file.allocator == before.current().file.allocator,
            Ok(()) => after.entry@.1 matches Some(Metadata::File(run))
                && metadata_run::<C,V,K,A,P>(run,policy)
                && editor::prepared(before,name,run.observed,run.planned)
                && run.before.0.0 == checked && run.before.1 == before.current().file.allocator
                && run.before.0.image() == before.image()
                && sections::edited(before,after,run.planned,r)
                && (run.planned is Err ==> after.current().file.kernel == run.after.0.0 &&
                    after.current().file.allocator == run.after.1),
        }
    }
}

// A caller can decide which ranges must be visited using only the original
// bytes, reservation limits, target name and extra-version predicate.
spec fn targets<P:Versions>(image:Seq<u8>, cap:editor::Capacity, name:Seq<u8>, policy:P)
    -> Option<Seq<(u64,u64)>>
{
    match metadata(image,|f| policy.accepts(f)) {
        Ok(t) => t.eligible(cap,name),
        Err(_) => None,
    }
}

// The caller sees one interval of native replies, including the initial
// flag check and the cache fill. Nothing assumes a plan was accepted.
proof fn progress<'a,C:Slot<Placement=A::Placement>,V:Views<'a>,
    K:Kernel,A:exact::Allocator,F:FnMut(&mut [u8])->bool,B:Reservations,P:Versions>(
    before:&SectionEditor<'_,K,A,F,B>, after:&SectionEditor<'_,K,A,F,B>, name:Seq<u8>, policy:P, r:Result<bool,Error>,
)
    requires before.admitted(), before.visits().len() == 0,
        finished::<C,V,K,A,F,B,P>(before,after,name,policy,r),
        usize::MAX == u64::MAX, advancing(before.state(),after.state()),
    ensures after.entry@.1 is Some, after.advancing(),
        after.entry@.1 matches Some(Metadata::File(run)) ==> run.terminal is None,
        match targets(before.image(),editor::capacity(before),name,policy) {
            None => r matches Err(e) && after.image() == before.image() && after.visits().len() == 0
                && editor::prepared(before,name,metadata(before.image(),|f| policy.accepts(f)),Err(e)),
            Some(ranges) => {
                let vs = after.visits();
                &&& r == Ok(sections::any_approved(vs))
                &&& vs.len() == ranges.len() && sections::follows(vs,ranges)
                &&& sections::edit_image(before.image(),after.image(),vs,vs.len() as int)
            },
        },
{
    if let Admission::File(open,checked,gate) = after.entry@.0.unwrap() {
        if gate is Err {
            artifact::mode_progress(open,checked,gate);
        }
        let run = after.entry@.1.unwrap()->File_0;
        if run.terminal is Some {
            assert(artifact::readable(checked,run.after.0.0));
            assert(artifact::reserved(run.before.1,run.after.1));
        }
    }
    assert(after.advancing());
}

fn edit_elf_sections_with_versions<V:for<'a> Views<'a>,
    K:Kernel,A:exact::Allocator,F:FnMut(&mut [u8])->bool,B:Reservations,P:Versions>(
    output:&mut SectionEditor<'_,K,A,F,B>, name:&[u8], accept_additional_version:P,
) -> (r:Result<bool,Error>)
    where A::Placement: VecViews,
    requires sections::accepts_visits(old(output).update),
        old(output).admitted(), old(output).entry@ == (None,None),
        old(output).visits().len() == 0, old(output).payload() is Ready,
    ensures finished::<cache::witness::Indexed<A::Placement>,V,K,A,F,B,_>(old(output),final(output),name@,accept_additional_version,r),
{
    sections::edit_admitted!(output, |editor| {
        let (slots, cache) = cache::witness::empty::<A::Placement>(verus_exec_expr!(Ghost(editor.image())));
        prepare_artifact::<cache::witness::Indexed<A::Placement>,V,K,A,F,B,P>(
            editor,name,accept_additional_version,&slots,cache,
        )
    })
}


#[derive(Clone, Copy)]
struct RejectVersions;

impl Versions for RejectVersions {
    closed spec fn accepts(self, fields:ElfHeaderVersion) -> bool { false }
    fn call(self, version:ElfHeaderVersion) -> bool { table_driver::reject_extra_version(version) }
}

fn edit_elf_sections<V:for<'a> Views<'a>,
    K:Kernel,A:exact::Allocator,F:FnMut(&mut [u8])->bool,B:Reservations>(
    output:&mut SectionEditor<'_,K,A,F,B>, name:&[u8],
) -> (r:Result<bool,Error>)
    where A::Placement: VecViews,
    requires sections::accepts_visits(old(output).update),
        old(output).admitted(), old(output).entry@ == (None,None),
        old(output).visits().len() == 0, old(output).payload() is Ready,
    ensures finished::<cache::witness::Indexed<A::Placement>,V,K,A,F,B,_>(old(output),final(output),name@,RejectVersions,r),
{
    edit_elf_sections_with_versions::<V,K,A,F,B,RejectVersions>(output,name,RejectVersions)
}

}
