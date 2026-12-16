//! Public archive normalization against the admitted artifact and reservation laws.

use crate::elf_exact_read::Allocator as ReadAllocator;
use crate::native_artifact::{self as artifact, Artifact, Error as NativeError, Kernel};
use crate::{
    header::{self, MAGIC, THIN_MAGIC},
    metadata,
};
use metadata::{ArchiveEdit, ArchiveInput, ArchiveWrites};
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

    spec fn gate(&self, end:&Self, r:ArchiveResult<A,()>) -> bool {
        &&& self.frame(end) && self.allocation == end.allocation
        &&& self.bytes() == end.bytes() && self.writes() == end.writes() && self.fault() == end.fault()
        &&& match (&self.output,&end.output) {
            (Artifact::Bytes(_),Artifact::Bytes(_)) => r is Ok,
            (Artifact::File(a),Artifact::File(b)) => exists|raw:Result<(),NativeError>|
                #[trigger] artifact::flag_event(a.file.kernel,b.file.kernel,raw) && r == translate::<A>(raw),
            _ => false,
        }
    }

    proof fn extend(&self, end:&Self)
        requires self.frame(end),
        ensures forall|start:&Self| start.frame(self) ==> #[trigger] start.frame(end),
    {
        assert forall|start:&Self| start.frame(self) implies #[trigger] start.frame(end) by {}
    }

    fn check_edit_mode(&mut self) -> (r:ArchiveResult<A,()>)
        ensures old(self).gate(final(self),r), final(self).ready() == old(self).ready(),
    {
        self.output.check_edit_mode().map_err(native_error)
    }

    fn size(&self) -> (s:u64)
        requires self.ready(),
        ensures s == self.bytes().len(),
    { self.output.admitted_size() }

    fn read_exact_at(&mut self, offset:u64, into:&mut [u8]) -> (r:ArchiveResult<A,()>)
        requires old(self).ready(), old(self).fault() is None,
            offset + old(into).len() <= old(self).bytes().len(),
        ensures metadata::unchanged(old(self),final(self)), metadata::keeps(old(self),final(self)),
            final(self).reserves() == old(self).reserves(), metadata::status(final(self)) == r,
            r is Ok ==> final(into)@ == old(self).bytes().subrange(offset as int,offset+old(into).len()),
            old(self).read_step(final(self),offset,old(into).len() as nat,r),
    {
        let r = self.output.read_exact_at(offset,into);
        let result = r.map_err(native_error);
        proof {
            self.fault = Ghost(match result { Err(e) => Some(e), _ => None });
            old(self).extend(self);
        }
        result
    }
}

impl<K:Kernel,R:ReadAllocator,A:OffsetAllocator> ArchiveWrites for Archive<'_,K,R,A> {
    type Error = ArchiveError<A>;
    // Stack reads need no owned buffer. The next reader keeps the admitted
    // file, its allocation state and the history of any previous rewrite.
    closed spec fn frame(&self,end:&Self) -> bool {
        &&& self.descriptor() == end.descriptor() && self.buffered() == end.buffered()
        &&& match (&self.output,&end.output) {
            (Artifact::Bytes(_),Artifact::Bytes(_)) => true,
            (Artifact::File(a),Artifact::File(b)) => a.size == b.size && a.file.allocator == b.file.allocator &&
                a.file.operations == b.file.operations && artifact::retains(&a.file.kernel,&b.file.kernel),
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
                && (r is Ok ==> bytes == self.bytes().subrange(at as int,at+len)),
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

    closed spec fn ready(&self) -> bool { self.output.ready() }
    closed spec fn descriptor(&self) -> Option<(u32,int,int,bool)> { self.output.descriptor() }
    closed spec fn bytes(&self) -> Seq<u8> { self.output.image() }
    closed spec fn memory(&self) -> bool { self.output.memory() }
    closed spec fn buffered(&self) -> bool { self.output.buffered() }
    closed spec fn fault(&self) -> Option<Self::Error> { self.fault@ }
    closed spec fn reserves(&self) -> Seq<metadata::Reservation<Self::Error>> {
        self.allocation.calls().map_values(
            |call:(nat,usize,Result<(),A::Error>)| (call.0,reservation(call.2)))
    }
    closed spec fn writes(&self) -> Seq<metadata::Write<Self::Error>> { self.writes@ }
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
}

impl<K:Kernel,R:ReadAllocator,A:OffsetAllocator> ArchiveInput for Archive<'_,K,R,A> {
    closed spec fn capacity(offsets:&Vec<u64>) -> usize { A::capacity(offsets) }

    fn magic(&mut self) -> (r:Result<[u8;8],Self::Error>) {
        let mut bytes = [0; 8];
        self.read_exact_at(0,&mut bytes)?;
        Ok(bytes)
    }

    fn read_header(&mut self, offset:u64) -> (r:Result<header::Raw,Self::Error>) {
        let mut bytes = [0; header::LENGTH];
        self.read_exact_at(offset,&mut bytes)?;
        Ok(bytes)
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
}

impl<K:Kernel,R:ReadAllocator,A:OffsetAllocator> ArchiveEdit for Archive<'_,K,R,A> {
    closed spec fn gate(&self, end:&Self, r:ArchiveResult<A,()>) -> bool { self.gate(end,r) }

    fn check_mode(&mut self) -> (r:ArchiveResult<A,()>) { self.check_edit_mode() }

    fn extent(&self) -> (s:u64) { self.size() }
}

// A native failure ends the scan at a read or the edit phase at a write.
// Earlier observations, including failures before this call, are irrelevant.
broadcast proof fn progress<'a,K:Kernel,R:ReadAllocator,A:OffsetAllocator>(
    begin:&Archive<'a,K,R,A>,checked:&Archive<'a,K,R,A>,end:&Archive<'a,K,R,A>,
)
    requires begin.fault() is None, begin.reserves().len() == 0, begin.available(end), #[trigger] begin.gate(checked,Ok(())),
        #[trigger] metadata::effects(checked,end,MAGIC@,THIN_MAGIC@,metadata::ZERO_FIELDS@),
    ensures if end.writes().len() == 0 { end.fault() is None }
        else { end.writes().last().2 is Ok },
{
    broadcast use artifact::read_progress, artifact::write_progress;
    let scan = choose|scan:&Archive<'a,K,R,A>| #[trigger] metadata::scanned(checked,scan,MAGIC@,THIN_MAGIC@,metadata::ZERO_FIELDS@) &&
        metadata::edits(scan,end);
    assert(begin.frame(scan));
    if end.writes().len() > 0 {
        let op = end.writes().last();
        let prev = choose|prev:&Archive<'a,K,R,A>| #[trigger] prev.write_step(end,op.0,op.1,op.2) &&
            metadata::edits(scan,prev);
        assert(begin.frame(prev));
        assert(prev.available(end));
    } else if end.fault() is Some {
        if end.allocation.calls().len() > 0 {
            assert(end.allocation.calls()[end.allocation.calls().len()-1].2 is Ok);
        }
        assert(scan == end);
        let r = metadata::status(end);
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
    requires old(output).ready(), old(output).fault() is None, old(output).writes().len() == 0,
        old(output).reserves().len() == 0,
    ensures old(output).bytes().len() <= u64::MAX, final(output).bytes().len() == old(output).bytes().len(),
        old(output).frame(final(output)), final(output).ready(), final(output).descriptor() == old(output).descriptor(),
        r matches Err(Error::Native(_)) ==> !old(output).memory(),
        old(output).available(final(output)) ==> r ==
            if metadata::plan(old(output).bytes(),old(output).bytes().len() as u64,MAGIC@,THIN_MAGIC@,metadata::ZERO_FIELDS@) is Some {
                Ok(())
            } else { Err(Error::Malformed) },
        r == Err(Error::Malformed) ==> final(output).fault() is None &&
            metadata::plan(old(output).bytes(),old(output).bytes().len() as u64,MAGIC@,THIN_MAGIC@,metadata::ZERO_FIELDS@) is None,
        r matches Err(Error::Reserve(e)) ==> final(output).reserves().len() > 0 &&
            final(output).reserves().last().1 == Err(Error::Reserve(e)),
        old(output).memory() && metadata::plan(old(output).bytes(),old(output).bytes().len() as u64,
            MAGIC@,THIN_MAGIC@,metadata::ZERO_FIELDS@) == Some(Seq::empty()) ==> r is Ok,
        (r is Err && old(output).gate(final(output),r)) ||
            (metadata::allocation_phase(final(output).reserves(),r)
                && (exists|checked:&Archive<'_,K,R,A>| old(output).gate(checked,Ok(()))
                    && #[trigger] metadata::effects(checked,final(output),MAGIC@,THIN_MAGIC@,metadata::ZERO_FIELDS@))
                && match metadata::plan(old(output).bytes(),old(output).bytes().len() as u64,
                    MAGIC@,THIN_MAGIC@,metadata::ZERO_FIELDS@) {
                    Some(edits) => final(output).reserves().len() <= edits.len()
                        && (final(output).fault() is None ==> metadata::reserved(final(output).reserves(),edits.len())),
                    None => true,
                }
                && metadata::applied(old(output).bytes(),old(output).bytes().len() as u64,
                MAGIC@,THIN_MAGIC@,metadata::ZERO_FIELDS@,final(output).fault(),final(output).writes(),final(output).bytes(),
                old(output).buffered(),old(output).memory(),Error::Malformed,r)
                && (r is Ok ==> metadata::plan(final(output).bytes(),old(output).bytes().len() as u64,
                    MAGIC@,THIN_MAGIC@,metadata::ZERO_FIELDS@) == Some(Seq::empty()))),
{
    broadcast use artifact::mode_progress, progress;
    let result = metadata::normalize_checked(output);
    proof { if let Ok(unit) = result { assert(unit == ()); } }
    result
}

}
