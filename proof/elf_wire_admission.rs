//! Compose the ELF wire law with actual positioned transfers and editor effects.

use crate::{
    elf::{self as editor, Reservations, TableValues},
    elf_exact_read as exact, elf_wire_tables as wire,
    native_artifact::{self as artifact, Artifact, Error, Kernel},
    sections,
    staged::{OpenFile, same_descriptor},
    table_driver::{ElfHeaderVersion, PolicyVisit, Request, Terminal},
};
use sections::{Payload, Visit};
use vstd::prelude::*;

verus! {

// The same artifact is borrowed from the mode check through the last
// payload write. Metadata requests refer to its state on entry.
pub(crate) type State<K,A> = (K,A);

pub(crate) open spec fn state<K:Kernel,A:exact::Allocator>(io:&Artifact<K,A>) -> State<K,A> {
    (io.file.kernel,io.file.allocator)
}

pub(crate) struct Trace<K:Kernel,A:exact::Allocator> {
    pub(crate) origin: Ghost<State<K,A>>,
    pub(crate) calls: Ghost<Seq<Request>>,
    pub(crate) terminal: Ghost<Terminal>,
}

// Exactly the nonempty requests cause allocations and native reads. A failed
// read is the last event, with its own reservation and partial transfer.
pub(crate) open spec fn loaded<K:Kernel,A:exact::Allocator>(
    origin:(K,A), after:(K,A), calls:Seq<Request>, failure:Terminal,
) -> bool
    decreases calls.len(),
{
    if calls.len() == 0 { origin == after && failure is None }
    else if calls.last().1 == 0 { failure is None && loaded(origin,after,calls.drop_last(),None) }
    else {
        exists|prior:(K,A),reply:Result<Vec<u8>,Error>|
            #[trigger] exact::exact_effect(prior,after,calls.last(),reply)
            && loaded(origin,prior,calls.drop_last(),None)
            && failure == match reply { Ok(_) => None, Err(e) => Some((calls.last(),e)) }
    }
}

// Carry the native frame and the terminal failure fact from each primitive.
pub(crate) open spec fn preserves<K:Kernel,A:exact::Allocator>(before:(K,A), after:(K,A), terminal:Terminal) -> bool {
    &&& artifact::retains(&before.0,&after.0)
    &&& before.1.reservations().is_prefix_of(after.1.reservations())
    &&& artifact::readable(before.0,after.0) && artifact::reserved(before.1,after.1)
        ==> (terminal matches Some((key,e)) ==> key.1 > usize::MAX && e == Error::AddressRange)
}

impl<K:Kernel,A:exact::Allocator> Artifact<K,A> {
    #[verifier::opaque]
    pub(crate) open spec fn active(&self,t:&Trace<K,A>) -> bool {
        let start = t.origin@;
        let now = state(self);
        &&& self.ready()
        &&& self.image() == start.0.bytes()
        &&& same_descriptor(&now.0,&start.0)
        &&& now.0.read_frame() == start.0.read_frame() && now.0.fd() == start.0.fd()
        &&& now.1.permitted_reservations() == start.1.permitted_reservations()
        &&& loaded(start,now,t.calls@,t.terminal@)
        &&& preserves(start,now,t.terminal@)
    }
}

spec fn metadata(image:Seq<u8>,accept:bool) -> Result<TableValues,Error> {
    wire::admission(image,accept).0.0
}

pub(crate) struct MetadataRun<K:Kernel,A> {
    pub(crate) before: State<K,A>,
    pub(crate) after: State<K,A>,
    pub(crate) requests: Seq<Request>,
    pub(crate) terminal: Terminal,
    pub(crate) version: Option<PolicyVisit>,
    pub(crate) observed: Result<TableValues,Error>,
    pub(crate) planned: Result<Seq<(u64,u64)>,Error>,
}

pub(crate) open spec fn retained<K:Kernel,A:exact::Allocator>(start:State<K,A>,end:State<K,A>) -> bool {
    &&& start.1.reservations().is_prefix_of(end.1.reservations())
    &&& artifact::retains(&start.0,&end.0)
}

// Conditions on the actual calls from metadata completion to the last
// payload effect. The count of reads, writes and callbacks remains open.
pub(crate) open spec fn advancing<K:Kernel,A:exact::Allocator>(start:State<K,A>,end:State<K,A>) -> bool {
    &&& artifact::reserved(start.1,end.1)
    &&& artifact::readable(start.0,end.0) && artifact::writable(start.0,end.0)
}

pub(crate) open spec fn delivered(r:Result<Vec<u8>,Error>) -> Result<Seq<u8>,Error> {
    match r { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) }
}

pub(crate) open spec fn loaded_payload<K:Kernel,A:exact::Allocator>(
    before:State<K,A>, after:State<K,A>, at:u64, size:u64, r:Result<Seq<u8>,Error>,
) -> bool {
    exists|raw:Result<Vec<u8>,exact::Error>|
        #[trigger] exact::exact_effect(before,after,(at,size),raw) && r == delivered(raw)
}

pub(crate) open spec fn applied<K:Kernel,A:exact::Allocator>(
    read:State<K,A>, end:State<K,A>, v:Visit, r:Result<(),Error>,
) -> bool {
    if !v.selected { end == read && r is Ok } else {
        read.1 == end.1 && artifact::write_attempt(read.0,end.0,v.offset,v.after,r)
    }
}

// A visit consumes the read that supplied the callback input. Only an
// approved callback may have a write, including a terminal failed one.
pub(crate) open spec fn visit<K:Kernel,A:exact::Allocator>(
    before:State<K,A>, end:State<K,A>, vs:Seq<Visit>, stop:Payload,
) -> bool {
    if let Payload::ReadFailed(at,n,e) = stop {
        loaded_payload(before,end,at,n,Err(e))
    } else {
        let v = vs.last();
        let r = match stop { Payload::WriteFailed(e) => Err(e), _ => Ok(()) };
        exists|read:State<K,A>| #[trigger] loaded_payload(before,read,v.offset,v.before.len() as u64,Ok(v.before))
            && applied(read,end,v,r)
    }
}

pub(crate) open spec fn effects<K:Kernel,A:exact::Allocator>(
    start:State<K,A>, end:State<K,A>, visits:Seq<Visit>, stop:Payload,
) -> bool
    decreases visits.len(), if stop is ReadFailed { 1int } else { 0int },
{
    if stop is Ready && visits.len() == 0 { start == end }
    else {
        &&& stop is ReadFailed || visits.len() > 0
        &&& exists|prior:State<K,A>| #[trigger] visit(prior,end,visits,stop) &&
            effects(start,prior,if stop is ReadFailed { visits } else { visits.drop_last() },Payload::Ready)
    }
}

pub(crate) proof fn visited<K:Kernel,A:exact::Allocator>(
    start:State<K,A>, prior:State<K,A>, read:State<K,A>, end:State<K,A>, vs:Seq<Visit>, v:Visit, r:Result<(),Error>,
)
    requires v.before.len() <= u64::MAX, effects(start,prior,vs,Payload::Ready),
        loaded_payload(prior,read,v.offset,v.before.len() as u64,Ok(v.before)), applied(read,end,v,r),
    ensures effects(start,end,vs.push(v),match r { Ok(_) => Payload::Ready, Err(e) => Payload::WriteFailed(e) }),
{
    let stop = match r { Ok(_) => Payload::Ready, Err(e) => Payload::WriteFailed(e) };
    if let Ok(unit) = r { assert(unit == ()); }
    assert(vs.push(v).last() == v);
    assert(vs.push(v).drop_last() =~= vs);
    assert(visit(prior,end,vs.push(v),stop));
}

// The checked handle is the start of inspection. The metadata endpoint is
// precisely the start of the first payload operation.
pub(crate) struct Session<K:Kernel,A,B> {
    pub(crate) allocation: B,
    pub(crate) run: Ghost<Option<MetadataRun<K,A>>>,
    pub(crate) stop: Ghost<Payload>,
    pub(crate) visits: Ghost<Seq<Visit>>,
}

impl<K:Kernel,A,B> Session<K,A,B> {
    pub(crate) open spec fn version(&self) -> Option<PolicyVisit> {
        match self.run@ { Some(run) => run.version, None => None }
    }
}

pub(crate) open spec fn inspected<K:Kernel,A:exact::Allocator>(
    image:Seq<u8>,name:Seq<u8>,cap:editor::Capacity,run:MetadataRun<K,A>,
) -> bool {
    let (expected,visit) = wire::admission(image,wire::accepted(run.version));
    &&& editor::prepared(cap,name,run.observed,run.planned)
    &&& run.requests.len() <= 4
    &&& run.version == if run.terminal is Some && run.requests.len() == 1 { None } else { visit }
    &&& run.before.0.bytes() == image && run.after.0.bytes() == image
    &&& run.after.0.read_frame() == run.before.0.read_frame() && run.after.0.fd() == run.before.0.fd()
    &&& loaded(run.before,run.after,run.requests,run.terminal)
    &&& preserves(run.before,run.after,run.terminal)
    &&& match run.terminal {
        Some((key,e)) => {
            &&& run.requests.is_prefix_of(expected.1) && run.requests.len() > 0 && run.requests.last() == key
            &&& run.observed == Err(e) && run.planned == Err(e)
        },
        None => (run.observed,run.requests) == expected,
    }
}

pub(crate) open spec fn mode<K:Kernel,A>(before:State<K,A>,checked:State<K,A>,r:Result<(),Error>) -> bool {
    &&& before.1 == checked.1
    &&& artifact::flag_event(before.0,checked.0,r) && artifact::retains(&before.0,&checked.0)
}

#[verifier::prophetic]
pub(crate) open spec fn finished<K:Kernel,A:exact::Allocator,B:Reservations,P:FnOnce(ElfHeaderVersion)->bool>(
    before:&Artifact<K,A>, after:&Artifact<K,A>, start:&Session<K,A,B>, end:&Session<K,A,B>,
    name:Seq<u8>, policy:P, r:Result<bool,Error>,
) -> bool {
    let origin = state(before);
    let last = state(after);
    let visits = end.visits@;
    &&& wire::answered(policy,end.version())
    &&& after.ready()
    &&& after.descriptor() == before.descriptor() && after.buffered() == before.buffered()
    &&& retained(origin,last)
    &&& match end.run@ {
        None => r matches Err(e) && mode(origin,last,Err(e))
            && after.image() == before.image() && visits.len() == 0 && end.stop@ is Ready,
        Some(run) => {
            &&& mode(origin,run.before,Ok(()))
            &&& inspected(before.image(),name,editor::capacity(&start.allocation),run)
            &&& retained(run.after,last) && effects(run.after,last,visits,end.stop@)
            &&& match run.planned {
                Err(e) => r == Err(e) && after.image() == before.image() && last == run.after
                    && visits.len() == 0 && end.stop@ is Ready,
                Ok(ranges) => sections::edited(before.image(),after,visits,end.stop@,ranges,advancing(run.after,last),r),
            }
        },
    }
}

// On a progressing descriptor the original image and the policy alone
// determine the visits, including their order and the exact edited bytes.
proof fn progress<K:Kernel,A:exact::Allocator,B:Reservations,P:FnOnce(ElfHeaderVersion)->bool>(
    before:&Artifact<K,A>, after:&Artifact<K,A>, start:&Session<K,A,B>, end:&Session<K,A,B>,
    name:Seq<u8>, policy:P, r:Result<bool,Error>,
)
    requires before.ready(), finished(before,after,start,end,name,policy,r),
        usize::MAX == u64::MAX, advancing(state(before),state(after)),
    ensures end.run@ is Some, end.run@.unwrap().terminal is None,
        advancing(end.run@.unwrap().after,state(after)),
        ({
            let cap = editor::capacity(&start.allocation);
            let result = metadata(before.image(),wire::accepted(end.version()));
            let vs = end.visits@;
            let targets = match result { Ok(t) => t.eligible(cap,name), Err(_) => None };
            match targets {
                None => r matches Err(e) && after.image() == before.image() && vs.len() == 0
                    && editor::prepared(cap,name,result,Err(e)),
                Some(ranges) => r == Ok(sections::any_approved(vs)) && vs.len() == ranges.len()
                    && sections::follows(vs,ranges) && sections::edit_image(before.image(),after.image(),vs,vs.len() as int),
            }
        }),
{
    let origin = state(before);
    let last = state(after);
    if end.run@ is None {
        artifact::mode_progress(origin.0,last.0,Err(r.err().unwrap()));
    } else {
        let checked = end.run@.unwrap().before.0;
        let run = end.run@.unwrap();
        assert(artifact::readable(checked,run.after.0));
        assert(artifact::reserved(run.before.1,run.after.1));
    }
}

}
