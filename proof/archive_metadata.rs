//! Public archive normalization against the admitted artifact and reservation laws.

use crate::elf_exact_read::Allocator as ReadAllocator;
use crate::native_artifact::{self as artifact, Artifact, Error as NativeError, Kernel};
use crate::{header, metadata};
use metadata::ArchiveEdit;
use vstd::{assert_seqs_equal, prelude::*};

verus! {

#[derive(Clone, Copy)]
enum Error<F: Copy> { Native(NativeError), Reserve(F), Malformed }

fn native_error<F:Copy>(e:NativeError) -> (r:Error<F>)
    ensures r == Error::Native(e)
{ Error::Native(e) }

fn reservation_error<F:Copy>(e:F) -> (r:Error<F>)
    ensures r == Error::Reserve(e)
{ Error::Reserve(e) }

trait OffsetAllocator {
    type Error: Copy;
    spec fn capacity(offsets:&Vec<u64>) -> usize;
    spec fn calls(&self) -> Seq<(nat,usize,Result<(),Self::Error>)>;
    fn try_reserve(&mut self, offsets:&mut Vec<u64>, count:usize) -> (r:Result<(),Self::Error>)
        ensures final(offsets)@ == old(offsets)@,
            r is Ok ==> old(offsets).len() + count <= Self::capacity(final(offsets)),
            final(self).calls() == old(self).calls().push((old(offsets).len() as nat,count,r));
}

type ArchiveError<A> = Error<<A as OffsetAllocator>::Error>;
type ArchiveResult<A,T> = Result<T,ArchiveError<A>>;

spec fn reservation<E:Copy>(r:Result<(),E>) -> Result<(),Error<E>> {
    match r { Ok(()) => Ok(()), Err(e) => Err(Error::Reserve(e)) }
}

spec fn translate<A:OffsetAllocator>(r:Result<(),NativeError>) -> ArchiveResult<A,()> {
    match r { Ok(()) => Ok(()), Err(e) => Err(Error::Native(e)) }
}

struct Archive<'a,K:Kernel,R:ReadAllocator,A:OffsetAllocator> {
    output: Artifact<'a,K,R>,
    allocation: A,
    fault: Ghost<Option<ArchiveError<A>>>,
    writes: Ghost<Seq<metadata::Write<ArchiveError<A>>>>,
}

impl<'a,K:Kernel,R:ReadAllocator,A:OffsetAllocator> Archive<'a,K,R,A> {
    spec fn available(&self,end:&Self) -> bool {
        &&& forall|i:int| self.allocation.calls().len() <= i < end.allocation.calls().len()
            ==> (#[trigger] end.allocation.calls()[i]).2 is Ok
        &&& match (&self.output,&end.output) {
            (Artifact::File(a),Artifact::File(b)) => artifact::readable(a.file.kernel,b.file.kernel) &&
                artifact::writable(a.file.kernel,b.file.kernel),
            _ => true,
        }
    }

    proof fn extend(&self, end:&Self)
        requires self.frame(end),
        ensures forall|start:&Self| start.frame(self) ==> #[trigger] start.frame(end),
    {
        assert forall|start:&Self| start.frame(self) implies #[trigger] start.frame(end) by {}
    }
}

impl<K:Kernel,R:ReadAllocator,A:OffsetAllocator> ArchiveEdit for Archive<'_,K,R,A> {
    type Error = ArchiveError<A>;
    // Stack reads need no owned buffer. The next reader keeps the admitted
    // file, its allocation state and the history of any previous rewrite.
    closed spec fn frame(&self,end:&Self) -> bool {
        &&& self.image().descriptor == end.image().descriptor && self.image().buffered == end.image().buffered
        &&& match (&self.output,&end.output) {
            (Artifact::Bytes(_),Artifact::Bytes(_)) => true,
            (Artifact::File(a),Artifact::File(b)) => a.size == b.size && a.file.allocator == b.file.allocator &&
                artifact::retains(&a.file.kernel,&b.file.kernel),
            _ => false,
        }
    }

    closed spec fn read_step(&self,end:&Self,at:u64,len:nat,r:Result<(),Self::Error>) -> bool {
        &&& self.frame(end) && self.allocation == end.allocation
        &&& self.writes == end.writes && self.output.image() == end.output.image()
        &&& self.fault@ is None && end.fault@ == match r { Err(e) => Some(e), _ => None }
        &&& match (&self.output,&end.output) {
            (Artifact::Bytes(_),Artifact::Bytes(_)) => r is Ok,
            (Artifact::File(a),Artifact::File(b)) => exists|raw:Result<(),NativeError>, bytes:Seq<u8>|
                #[trigger] artifact::read_attempt(a.file.kernel,b.file.kernel,at,bytes,raw)
                && bytes.len() == len && r == translate::<A>(raw)
                && (r is Ok ==> bytes == self.image().bytes.subrange(at as int,at+len)),
            _ => false,
        }
    }

    closed spec fn reserve_step(&self,end:&Self,r:Result<(),Self::Error>) -> bool {
        let call = end.allocation.calls().last();
        &&& self.output == end.output && self.writes == end.writes
        &&& end.allocation.calls() == self.allocation.calls().push(call)
        &&& call.0 == self.reserves().len() && call.1 == 1 && r == reservation(call.2)
    }

    closed spec fn write_step(&self,end:&Self,at:u64,bytes:Seq<u8>,r:Result<(),Self::Error>) -> bool {
        &&& self.frame(end) && self.allocation == end.allocation && self.fault() == end.fault()
        &&& match (&self.output,&end.output) {
            (Artifact::Bytes(_),Artifact::Bytes(_)) => r is Ok,
            (Artifact::File(a),Artifact::File(b)) => exists|raw:Result<(),NativeError>|
                #[trigger] artifact::write_attempt(a.file.kernel,b.file.kernel,at,bytes,raw)
                && r == translate::<A>(raw),
            _ => false,
        }
    }

    closed spec fn image(&self) -> metadata::Image<Self::Error> {
        metadata::Image {
            ready:self.output.ready(), bytes:self.output.image(), descriptor:self.output.descriptor(),
            buffered:self.output.buffered(), writes:self.writes@,
        }
    }
    closed spec fn fault(&self) -> Option<Self::Error> { self.fault@ }
    closed spec fn reserves(&self) -> Seq<metadata::Reservation<Self::Error>> {
        self.allocation.calls().map_values(
            |call:(nat,usize,Result<(),A::Error>)| (call.0,reservation(call.2)))
    }
    closed spec fn invalid() -> Self::Error { Error::Malformed }

    fn write(&mut self, offset:u64, value:&[u8]) -> (r:Result<(),Self::Error>) {
        let r = self.output.write(offset,value).map_err(native_error);
        proof {
            self.writes = Ghost(self.writes@.push((offset,value@,r)));
            old(self).extend(self);
        }
        r
    }

    fn malformed(&self) -> Self::Error { Error::Malformed }

    closed spec fn capacity(offsets:&Vec<u64>) -> usize { A::capacity(offsets) }

    fn read(&mut self, offset:u64, into:&mut [u8]) -> (r:ArchiveResult<A,()>) {
        let r = self.output.read_exact(offset,into);
        let result = r.map_err(native_error);
        proof {
            self.fault = Ghost(match result { Err(e) => Some(e), _ => None });
            old(self).extend(self);
        }
        result
    }

    fn reserve(&mut self, offsets:&mut Vec<u64>) -> (r:Result<(),Self::Error>) {
        let r = self.allocation.try_reserve(offsets,1).map_err(reservation_error);
        proof {
            self.fault = Ghost(match r { Err(e) => Some(e), _ => None });
            old(self).extend(self);
            let before = old(self).allocation.calls();
            let after = self.allocation.calls();
            assert_seqs_equal!(self.reserves() == old(self).reserves().push((old(offsets).len() as nat,r)),
                j => {
                    if j < before.len() { assert(after[j] == before[j]); }
                    else { assert(after[j] == after.last()); }
                }
            );
        }
        r
    }

    closed spec fn gate(&self, end:&Self, r:ArchiveResult<A,()>) -> bool {
        &&& self.frame(end) && self.allocation == end.allocation
        &&& self.image().bytes == end.image().bytes && self.image().writes == end.image().writes && self.fault() == end.fault()
        &&& match (&self.output,&end.output) {
            (Artifact::Bytes(_),Artifact::Bytes(_)) => r is Ok,
            (Artifact::File(a),Artifact::File(b)) => exists|raw:Result<(),NativeError>|
                #[trigger] artifact::flag_event(a.file.kernel,b.file.kernel,raw) && r == translate::<A>(raw),
            _ => false,
        }
    }

    fn check_mode(&mut self) -> (r:ArchiveResult<A,()>) {
        self.output.check_edit_mode().map_err(native_error)
    }

    fn extent(&self) -> (s:u64) { self.output.admitted_size() }
}

// A native failure ends the scan at a read or the edit phase at a write.
// Earlier observations, including failures before this call, are irrelevant.
broadcast proof fn progress<'a,K:Kernel,R:ReadAllocator,A:OffsetAllocator>(
    begin:&Archive<'a,K,R,A>,checked:&Archive<'a,K,R,A>,end:&Archive<'a,K,R,A>,
)
    requires begin.fault() is None, begin.reserves().len() == 0, begin.available(end), #[trigger] begin.gate(checked,Ok(())),
        #[trigger] metadata::effects(checked,end),
    ensures if end.image().writes.len() == 0 { end.fault() is None }
        else { end.image().writes.last().2 is Ok },
{
    broadcast use artifact::read_progress, artifact::write_progress;
    let scan = choose|scan:&Archive<'a,K,R,A>| #[trigger] metadata::scanned(checked,scan) &&
        metadata::edits(scan,end);
    assert(begin.frame(scan));
    if end.image().writes.len() > 0 {
        let op = end.image().writes.last();
        let prev = choose|prev:&Archive<'a,K,R,A>| #[trigger] prev.write_step(end,op.0,op.1,op.2) &&
            metadata::edits(scan,prev);
        assert(begin.frame(prev));
        assert(prev.available(end));
    } else if end.fault() is Some {
        if end.allocation.calls().len() > 0 {
            assert(end.allocation.calls()[end.allocation.calls().len()-1].2 is Ok);
        }
        assert(scan == end);
        let r = metadata::status(end.fault());
        if checked.read_step(end,0,8,r) {
            assert(checked.available(end));
        } else {
            let (prev,at,thin) = choose|prev:&Archive<'a,K,R,A>,at:u64,thin:bool|
                #[trigger] metadata::through(checked,prev,at,thin,metadata::ZERO_FIELDS@) &&
                metadata::member(prev,end,at,None,thin,metadata::ZERO_FIELDS@);
            assert(begin.frame(prev));
            assert(prev.read_step(end,at,header::LENGTH as nat,r));
            assert(prev.available(end));
        }
    }
}

fn normalize<K:Kernel,R:ReadAllocator,A:OffsetAllocator>(output:&mut Archive<'_,K,R,A>) -> (r:ArchiveResult<A,()>)
    requires old(output).image().ready, old(output).fault() is None, old(output).image().writes.len() == 0,
        old(output).reserves().len() == 0,
    ensures metadata::normalization(old(output),final(output),r),
        r matches Err(Error::Native(_)) ==> old(output).image().descriptor is Some,
        old(output).available(final(output)) ==> r ==
            if metadata::plan(old(output).image().bytes) is Some {
                Ok(())
            } else { Err(Error::Malformed) },
        r == Err(Error::Malformed) ==> final(output).fault() is None &&
            metadata::plan(old(output).image().bytes) is None,
        r matches Err(Error::Reserve(e)) ==> final(output).reserves().len() > 0 &&
            final(output).reserves().last().1 == Err(Error::Reserve(e)),
        old(output).image().descriptor is None && metadata::plan(old(output).image().bytes) == Some(Seq::empty()) ==> r is Ok,
{
    broadcast use artifact::mode_progress, progress;
    let result = metadata::normalize_checked(output);
    proof { if let Ok(unit) = result { assert(unit == ()); } }
    result
}

}
