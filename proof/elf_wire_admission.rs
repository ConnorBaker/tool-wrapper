//! Compose the ELF wire law with actual positioned transfers and editor effects.

use crate::{
    bytes::borrowed::{Slice, allocation, displaced},
    elf::{self as editor, Fault, Plan, TableValues},
    elf_exact_read::{self as exact, Error as ReadFailure},
    elf_wire_tables::{self as wire, Error},
    native_artifact::{self as artifact, Artifact, Backing, FileArtifact, Kernel},
    sections,
    staged::{OpenFile, same_descriptor},
    table_driver::{
        self, ElfHeaderVersion, PolicyVisit, Rejection, Request, Source, Terminal, Trace,
    },
};
use editor::Source as _;
use sections::{Edits as _, Payload, Visit};
use vstd::prelude::*;

verus! {

struct FileState<K, A> {
    io: (K,A),
    calls: Ghost<Seq<Request>>,
    terminal: Ghost<Terminal>,
}

impl<K, A> Trace for FileState<K, A> {
    closed spec fn calls(&self) -> Seq<Request> { self.calls@ }
    closed spec fn terminal(&self) -> Terminal { self.terminal@ }
}

struct FileImage<K, A> {
    size: u64,
    origin: Ghost<(K, A)>,
}

// Exactly the nonempty requests cause allocations and native reads. A failed
// read is the last event, with its own reservation and partial transfer.
spec fn loaded<K:Kernel,A:exact::Allocator>(
    origin:(K,A), after:(K,A), calls:Seq<Request>, failure:Terminal,
) -> bool
    decreases calls.len(),
{
    if calls.len() == 0 { origin == after && failure is None }
    else if calls.last().1 == 0 { failure is None && loaded(origin,after,calls.drop_last(),None) }
    else {
        exists|prior:(K,A),reply:Result<Vec<u8>,ReadFailure>|
            #[trigger] exact::exact_effect(prior,after,calls.last(),reply)
            && loaded(origin,prior,calls.drop_last(),None)
            && failure == match reply { Ok(_) => None, Err(e) => Some((calls.last(),e)) }
    }
}

// Carry the native frame and the terminal failure fact from each primitive.
spec fn preserves<K:Kernel,A:exact::Allocator>(before:(K,A), after:(K,A), terminal:Terminal) -> bool {
    &&& artifact::retains(&before.0,&after.0)
    &&& before.1.reservations().is_prefix_of(after.1.reservations())
    &&& artifact::readable(before.0,after.0) && artifact::reserved(before.1,after.1)
        ==> (terminal matches Some((key,e)) ==> key.1 > usize::MAX && e == ReadFailure::AddressRange)
}

fn reject(fault: Rejection) -> (e: Error)
    ensures e == wire::diagnostic(fault),
{
    match fault {
        Rejection::Identification => Error::Identification,
        Rejection::Malformed => Error::Malformed,
        Rejection::UnsupportedVersion => Error::UnsupportedVersion,
        Rejection::CompressedNames => Error::CompressedNames,
    }
}

impl<K:Kernel,A:exact::Allocator> Source for FileImage<K,A> {
    type Error = Error;
    type State = FileState<K,A>;

    closed spec fn snapshot(&self) -> Seq<u8> { self.origin@.0.bytes() }
    closed spec fn io_error(error:ReadFailure) -> Error { Error::Io(error) }
    closed spec fn diagnostic(fault:Rejection) -> Error { wire::diagnostic(fault) }
    closed spec fn active(&self,state:&Self::State) -> bool {
        &&& self.size == self.snapshot().len()
        &&& self.snapshot() == state.io.0.bytes()
        &&& same_descriptor(&state.io.0,&self.origin@.0)
        &&& state.io.0.read_frame() == self.origin@.0.read_frame()
        &&& state.io.0.fd() == self.origin@.0.fd()
        &&& state.io.1.permitted_reservations().contains(state.io.1.reservations())
        &&& state.io.1.permitted_reservations() == self.origin@.1.permitted_reservations()
        &&& loaded(self.origin@,state.io,state.calls(),state.terminal())
        &&& preserves(self.origin@,state.io,state.terminal())
    }

    fn length(&self) -> u64 { self.size }
    fn reject(fault:Rejection) -> Error { reject(fault) }
    fn read<'a>(&'a self, at:u64,count:u64,storage:&'a mut Vec<u8>, state:&mut Self::State)
        -> (r:Result<&'a [u8], Error>)
    {
        let ghost before = *state;
        state.calls = Ghost(state.calls@.push((at,count)));
        proof {
            assert(state.calls@.drop_last() =~= before.calls@);
            assert(state.calls@.last() == (at,count));
        }
        if count == 0 {
            proof { assert(self.snapshot().subrange(at as int,at as int) =~= Seq::<u8>::empty()); }
            return Ok(&[]);
        }
        let reply = exact::read_file(&mut state.io.0,&mut state.io.1,at,count);
        state.terminal = Ghost(match reply { Ok(_) => None, Err(e) => Some(((at,count),e)) });
        proof {
            assert(exact::exact_effect(before.io,state.io,state.calls@.last(),reply));
            assert(loaded(self.origin@,state.io,state.calls(),state.terminal()));
            if artifact::readable(self.origin@.0,state.io.0) && artifact::reserved(self.origin@.1,state.io.1) {
                artifact::snapshot_progress(before.io,state.io,(at,count),reply);
            }
            before.io.0.live();
            state.io.0.live();
        }
        match reply {
            Ok(bytes) => {
                *storage = bytes;
                let part = Slice::from_vec_range(storage,0..storage.len());
                proof {
                    assert(part@ =~= bytes@);
                    assert(displaced(part.pointer(),allocation(&bytes),0));
                }
                Ok(part.bytes())
            },
            Err(e) => Err(Error::Io(e)),
        }
    }
}

pub(super) struct MemoryTrace(Ghost<Seq<Request>>);
impl Trace for MemoryTrace {
    closed spec fn calls(&self) -> Seq<Request> { self.0@ }
    open spec fn terminal(&self) -> Terminal { None }
}

impl Source for &mut [u8] {
    type Error = Error;
    type State = MemoryTrace;

    closed spec fn snapshot(&self) -> Seq<u8> { (*self)@ }
    closed spec fn io_error(error:ReadFailure) -> Error { Error::Io(error) }
    closed spec fn diagnostic(fault:Rejection) -> Error { wire::diagnostic(fault) }
    closed spec fn active(&self,_:&Self::State) -> bool { (*self)@.len() <= usize::MAX }

    fn length(&self) -> u64 { self.len() as u64 }
    fn reject(fault:Rejection) -> Error { reject(fault) }
    fn read<'a>(&'a self, at:u64,count:u64,_:&'a mut Vec<u8>,state:&mut Self::State)
        -> (r:Result<&'a [u8], Error>)
    {
        state.0 = Ghost(state.0@.push((at,count)));
        Ok(table_driver::memory(self,at,count))
    }
}

// Both sources must implement the same value and ordered requests.
spec fn metadata(image:Seq<u8>,accept:bool) -> Result<TableValues,Error> {
    wire::admission::<&mut [u8]>(image,accept).0.0
}

trait Reservations {
    type Error;
    spec fn budget<T>(&self) -> nat;
    fn try_reserve<T>(&self, items:&mut Vec<T>, count:usize) -> (r:Result<(),Self::Error>)
        requires count == 1,
        ensures final(items)@ == old(items)@, (r is Ok) == (old(items).len() < self.budget::<T>());
}

struct MetadataRun<K:Kernel,A> {
    before: (K,A),
    after: (K,A),
    requests: Seq<Request>,
    terminal: Terminal,
    version: Option<PolicyVisit>,
    observed: Result<TableValues,Error>,
    planned: Result<Seq<(u64,u64)>,Error>,
}

struct MemoryRun {
    request: table_driver::Observation<TableValues,Error>,
    planned: Result<Seq<(u64,u64)>,Error>,
    version: Option<PolicyVisit>,
}

enum Admission<K> { File(K, K, Result<(),artifact::Error>), Memory }
enum Metadata<K:Kernel,A> { File(MetadataRun<K,A>), Memory(MemoryRun,A) }
type Entry<K,A> = (Option<Admission<K>>, Option<Metadata<K,A>>);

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
            #[trigger] exact::exact_effect((open,before.1),(end,after.1),(at,size),raw)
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

struct SectionEditor<'f,K:Kernel,A:exact::Allocator,B> {
    output: Option<Artifact<'f,K,A>>,
    buffer_allocator: Option<A>,
    allocation: B,
    entry: Ghost<Entry<K,A>>,
    payload: Ghost<Payload<Error>>,
    visits: Ghost<Seq<Visit>>,
}

impl<'f,K:Kernel,A:exact::Allocator,B> SectionEditor<'f,K,A,B> {
    spec fn admitted(&self) -> bool {
        self.output matches Some(a) && a.ready() &&
            (a.memory() ==> (self.buffer_allocator matches Some(alloc)
                && alloc.permitted_reservations().contains(alloc.reservations())))
    }

    spec fn version(&self) -> Option<PolicyVisit> {
        match self.entry@.1 {
            Some(Metadata::File(run)) => run.version,
            Some(Metadata::Memory(run,_)) => run.version,
            None => None,
        }
    }

    spec fn file_ready(&self) -> bool { self.admitted() && self.output.unwrap() is File }

    spec fn current(&self) -> FileArtifact<K,A>
        recommends self.file_ready(),
    { self.output.unwrap().file_case() }


    spec fn state(&self) -> State<K,A> {
        if self.file_ready() { (Some(self.current().file.kernel),self.current().file.allocator) }
        else { (None,self.buffer_allocator.unwrap()) }
    }

    spec fn origin(&self) -> State<K,A> {
        match self.entry@.1.unwrap() {
            Metadata::File(run) => (Some(run.after.0),run.after.1),
            Metadata::Memory(_,allocator) => (None,allocator),
        }
    }

    fn check_edit_mode(&mut self) -> (r: Result<(),Error>)
        requires old(self).admitted(), old(self).entry@.0 is None,
        ensures final(self).admitted(), final(self).allocation == old(self).allocation,
            old(self).file_ready() ==> artifact::retains(&old(self).current().file.kernel,&final(self).current().file.kernel),
            final(self).output.unwrap().descriptor() == old(self).output.unwrap().descriptor(),
            final(self).output.unwrap().image() == old(self).output.unwrap().image(),
            final(self).output.unwrap().buffered() == old(self).output.unwrap().buffered(),
            final(self).payload == old(self).payload, final(self).visits == old(self).visits,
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
            final(self).payload == old(self).payload, final(self).visits == old(self).visits,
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
                    #[trigger] exact::exact_effect((start.0.unwrap(),start.1),
                        (end.0.unwrap(),end.1),(offset,size),v)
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

impl<K:Kernel,A:exact::Allocator,B:Reservations> editor::Source for SectionEditor<'_,K,A,B> {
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

    fn error(&self, fault:Fault) -> Error {
        match fault {
            Fault::Malformed => Error::Malformed,
            Fault::Compressed => Error::CompressedSection,
        }
    }
    fn reserve<T>(&self, items:&mut Vec<T>) -> Result<(),Error> { self.allocation.try_reserve(items,1).map_err(allocation_error) }
}

impl<K:Kernel,A:exact::Allocator,B:Reservations> sections::Edits for SectionEditor<'_,K,A,B> {
    type Entry = Entry<K,A>;
    closed spec fn entry(&self) -> Self::Entry { self.entry@ }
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

    fn record(&mut self, visit:Ghost<Visit>) {
        self.visits = Ghost(self.visits@.push(visit@));
        proof { assert(self.visits@.drop_last() =~= old(self).visits@); }
        self.payload = Ghost(if visit@.selected { Payload::AwaitingWrite } else { Payload::Ready });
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

// The reader witness is tied to the starting descriptor image and the
// actual version policy. Table storage is released before edits.
spec fn metadata_run<K:Kernel,A:exact::Allocator>(run:MetadataRun<K,A>) -> bool {
    let image = run.before.0.bytes();
    let (expected,visit) = wire::admission::<&mut [u8]>(image,wire::accepted(run.version));
    &&& run.after.0.read_frame() == run.before.0.read_frame()
    &&& run.after.0.fd() == run.before.0.fd()
    &&& run.after.0.bytes() == image
    &&& loaded(run.before,run.after,run.requests,run.terminal)
    &&& preserves(run.before,run.after,run.terminal)
    &&& run.requests.len() <= 4
    &&& run.version == if run.terminal is Some && run.requests.len() == 1 { None } else { visit }
    &&& match run.terminal {
        Some((key,e)) => {
            &&& run.requests.is_prefix_of(expected.1) && run.requests.len() > 0 && run.requests.last() == key
            &&& run.observed == Err(Error::Io(e)) && run.planned == Err(Error::Io(e))
        },
        None => (run.observed,run.requests) == expected,
    }
}

spec fn memory_run<K:Kernel,A:exact::Allocator>(
    input:Option<Artifact<'_,K,A>>, run:MemoryRun,
) -> bool {
    input matches Some(Artifact::Bytes(bytes)) && wire::admission::<&mut [u8]>(bytes@,wire::accepted(run.version)) == (run.request,run.version)
}

fn prepare_artifact<K:Kernel,A:exact::Allocator,
    B:Reservations,P:FnOnce(ElfHeaderVersion)->bool>(
    io: &mut SectionEditor<'_,K,A,B>, name:&[u8], accept_additional_version: P,
) -> (plan:Result<Plan,Error>)
    requires old(io).admitted(), old(io).entry@.1 is None, wire::callable(accept_additional_version),
    ensures
        wire::answered(accept_additional_version,final(io).version()),
        final(io).admitted(), final(io).image() == old(io).image(),
        final(io).descriptor() == old(io).descriptor(), final(io).buffered() == old(io).buffered(),
        final(io).buffer_allocator == old(io).buffer_allocator,
        final(io).visits == old(io).visits, final(io).payload == old(io).payload,
        final(io).entry@.0 == old(io).entry@.0,
        if old(io).file_ready() {
            &&& final(io).file_ready()
            &&& artifact::retains(&old(io).current().file.kernel,&final(io).current().file.kernel)
            &&& final(io).entry@.1 matches Some(Metadata::File(run))
            && metadata_run(run)
            && editor::prepared(old(io),name@,run.observed,run.planned)
            && run.before == (old(io).current().file.kernel,old(io).current().file.allocator)
            && run.before.0.bytes() == old(io).image()
            && run.after == (final(io).current().file.kernel,final(io).current().file.allocator)
            && editor::meaning(plan) == run.planned
        } else {
            &&& final(io).output == old(io).output
            &&& final(io).entry@.1 matches Some(Metadata::Memory(run,allocator))
            && allocator == old(io).buffer_allocator.unwrap()
            && memory_run(old(io).output,run)
            && editor::prepared(old(io),name@,run.request.0,run.planned)
            && editor::meaning(plan) == run.planned
        },
        plan matches Ok(p) ==> editor::fits(p@,old(io).image().len()) && editor::disjoint(p@),
{

    let policy = accept_additional_version;
    let mut rows = Vec::new();
    let mut names = Vec::new();
    let mut version = Ghost(None);
    if let Artifact::Bytes(bytes) = io.output.as_ref().unwrap() {
        let mut state = MemoryTrace(Ghost(Seq::empty()));
        proof { assert(bytes@.len() == bytes.len()); }
        let tables = table_driver::admit(bytes,policy,&mut rows,&mut names,&mut state,&mut version);
        let ghost request = (editor::values(tables),state.calls());
        let plan = editor::prepare(&*io,name,tables);
        io.entry = Ghost((io.entry@.0,Some(Metadata::Memory(MemoryRun {
            request, planned:editor::meaning(plan), version:version@,
        },io.buffer_allocator.unwrap()))));
        return plan;
    }

    let artifact = io.output.take().unwrap();
    let Artifact::File(FileArtifact { file:Backing {kernel,allocator}, size }) = artifact else {
        return Err(Error::Malformed);
    };
    let origin = Ghost((kernel,allocator));
    let mut state = FileState {
        io: (kernel,allocator), calls:Ghost(Seq::empty()), terminal:Ghost(None),
    };
    let data = FileImage::<K,A> { size, origin };
    proof {
        kernel.live();
        assert(state.io.1.permitted_reservations().contains(state.io.1.reservations()));
        assert(loaded(origin@,state.io,state.calls(),None));
        assert(data.active(&state));
    }
    let tables = table_driver::admit(&data,policy,&mut rows,&mut names,&mut state,&mut version);
    let ghost observed = editor::values(tables);
    let ghost terminal = state.terminal();
    let ghost endpoint = state.io;
    let (kernel, allocator) = state.io;
    proof {
        kernel.live();
        assert(endpoint.0.bytes() == origin@.0.bytes());
        let accept = wire::accepted(version@);
        wire::bounds::<FileImage<K,A>>(data.snapshot(),accept);
        assert(wire::admission::<FileImage<K,A>>(data.snapshot(),accept)
            == wire::admission::<&mut [u8]>(data.snapshot(),accept));
    }
    io.output = Some(Artifact::File(FileArtifact { file:Backing { kernel,allocator }, size }));
    let plan = editor::prepare(&*io,name,tables);
    let ghost run = MetadataRun {
        before:origin@, after:endpoint, requests:state.calls@, terminal,
        version:version@, observed, planned:editor::meaning(plan),
    };
    proof { assert(metadata_run(run)); }
    io.entry = Ghost((io.entry@.0,Some(Metadata::File(run))));
    plan
}

#[verifier::prophetic]
spec fn finished<K:Kernel,A:exact::Allocator,F:FnMut(&mut [u8])->bool,B:Reservations,P:FnOnce(ElfHeaderVersion)->bool>(
    before:&SectionEditor<'_,K,A,B>, after:&SectionEditor<'_,K,A,B>, first:F, last:F, name:Seq<u8>, policy:P, r:Result<bool,Error>,
) -> bool
{
    &&& wire::answered(policy,after.version())
    &&& sections::callbacks(first,last,after.visits())
    &&& after.admitted() && after.descriptor() == before.descriptor()
    &&& after.buffered() == before.buffered()
    &&& if !before.file_ready() {
        &&& after.entry@.0 == Some(Admission::Memory)
        &&& after.entry@.1 matches Some(Metadata::Memory(run,allocator))
            && allocator == before.buffer_allocator.unwrap()
            && memory_run(before.output,run)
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
                && metadata_run(run)
                && editor::prepared(before,name,run.observed,run.planned)
                && run.before.0 == checked && run.before.1 == before.current().file.allocator
                && run.before.0.bytes() == before.image()
                && sections::edited(before,after,run.planned,r)
                && (run.planned is Err ==> after.current().file.kernel == run.after.0 &&
                    after.current().file.allocator == run.after.1),
        }
    }
}

// A caller can decide which ranges must be visited using only the original
// bytes, reservation limits, target name and returned version decision.
spec fn targets(image:Seq<u8>, cap:editor::Capacity, name:Seq<u8>, accept:bool)
    -> Option<Seq<(u64,u64)>>
{
    match metadata(image,accept) {
        Ok(t) => t.eligible(cap,name),
        Err(_) => None,
    }
}

// The caller sees one interval of native replies, including the initial
// flag check and the metadata reads. Nothing assumes a plan was accepted.
proof fn progress<K:Kernel,A:exact::Allocator,F:FnMut(&mut [u8])->bool,B:Reservations,P:FnOnce(ElfHeaderVersion)->bool>(
    before:&SectionEditor<'_,K,A,B>, after:&SectionEditor<'_,K,A,B>, first:F, last:F, name:Seq<u8>, policy:P, r:Result<bool,Error>,
)
    requires before.admitted(), before.visits().len() == 0,
        finished::<K,A,F,B,P>(before,after,first,last,name,policy,r),
        usize::MAX == u64::MAX, advancing(before.state(),after.state()),
    ensures after.entry@.1 is Some, after.advancing(),
        after.entry@.1 matches Some(Metadata::File(run)) ==> run.terminal is None,
        match targets(before.image(),editor::capacity(before),name,wire::accepted(after.version())) {
            None => r matches Err(e) && after.image() == before.image() && after.visits().len() == 0
                && editor::prepared(before,name,metadata(before.image(),wire::accepted(after.version())),Err(e)),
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
            assert(artifact::readable(checked,run.after.0));
            assert(artifact::reserved(run.before.1,run.after.1));
        }
    }
    assert(after.advancing());
}

fn edit_elf_sections_with_versions<K:Kernel,A:exact::Allocator,F:FnMut(&mut [u8])->bool,B:Reservations,P:FnOnce(ElfHeaderVersion)->bool>(
    output:&mut SectionEditor<'_,K,A,B>, update:&mut F, name:&[u8], accept_additional_version:P,
) -> (r:Result<bool,Error>)
    requires wire::callable(accept_additional_version), sections::accepts_visits(*old(update)),
        old(output).admitted(), old(output).entry@ == (None,None),
        old(output).visits().len() == 0, old(output).payload() is Ready,
    ensures finished::<K,A,F,B,_>(old(output),final(output),*old(update),*final(update),name@,accept_additional_version,r),
{
    output.check_edit_mode()?;
    let plan = prepare_artifact(output,name,accept_additional_version)?;
    sections::edit(output,update,plan)
}

fn edit_elf_sections<K:Kernel,A:exact::Allocator,F:FnMut(&mut [u8])->bool,B:Reservations>(
    output:&mut SectionEditor<'_,K,A,B>, update:&mut F, name:&[u8],
) -> (r:Result<bool,Error>)
    requires sections::accepts_visits(*old(update)),
        old(output).admitted(), old(output).entry@ == (None,None),
        old(output).visits().len() == 0, old(output).payload() is Ready,
    ensures finished::<K,A,F,B,_>(old(output),final(output),*old(update),*final(update),name@,table_driver::reject_extra_version,r),
        !wire::accepted(final(output).version()),
{
    edit_elf_sections_with_versions(output,update,name,table_driver::reject_extra_version)
}

}
