//! Public archive normalization against the admitted artifact and reservation laws.

use crate::elf_exact_read::Allocator as ReadAllocator;
use crate::native_artifact::{Artifact, Error as NativeError, Kernel};
use crate::{header, metadata};
use metadata::{ArchiveInput, ArchiveWrites};
use vstd::{assert_seqs_equal, prelude::*};

macro_rules! native {
    ($file:literal) => {
        include!(concat!(env!("NATIVE_ARCHIVE_METADATA"), "/", $file, ".rs"))
    };
}

verus! {

include! { concat!(env!("NATIVE_ARCHIVE_METADATA"), "/constants.rs") }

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

spec fn discard_bytes<T,E>(r:Result<T,E>) -> Result<(),E> {
    match r { Ok(_) => Ok(()), Err(e) => Err(e) }
}

spec fn translate_read<A:OffsetAllocator>(r:Result<(),NativeError>) -> ArchiveResult<A,()> {
    match r { Ok(()) => Ok(()), Err(e) => Err(Error::Native(e)) }
}

struct Archive<'a,K:Kernel,R:ReadAllocator,A:OffsetAllocator> {
    output: Artifact<'a,K,R>,
    allocation: A,
    mode: Ghost<Option<ArchiveResult<A,()>>>,
    fault: Ghost<Option<ArchiveError<A>>>,
    last_read: Ghost<Option<(u64,nat,Result<(),NativeError>)>>,
    writes: Ghost<Seq<metadata::Write<ArchiveError<A>>>>,
}

impl<'a,K:Kernel,R:ReadAllocator,A:OffsetAllocator> Archive<'a,K,R,A> {
    fn check_edit_mode(&mut self) -> (r:ArchiveResult<A,()>)
        requires old(self).mode@ is None, old(self).last_read@ is None,
            old(self).writes@.len() == 0, old(self).reserves().len() == 0,
        ensures final(self).last_read@ is None,
            final(self).ready() == old(self).ready(), final(self).descriptor() == old(self).descriptor(),
            final(self).mode@ == Some(r), final(self).fault@ == old(self).fault@,
            final(self).writes@ == old(self).writes@, final(self).bytes() == old(self).bytes(),
            final(self).memory() == old(self).memory(), final(self).buffered() == old(self).buffered(),
            final(self).allocation.calls() == old(self).allocation.calls(),
            final(self).reserves() == old(self).reserves(),
    {
        let r = self.output.check_edit_mode().map_err(native_error);
        proof { self.mode = Ghost(Some(r)); }
        r
    }

    fn size(&self) -> (s:u64)
        requires self.ready(),
        ensures s == self.bytes().len(),
    { self.output.size() }

    // The native positioned read reports an errno, UnexpectedEof, or the
    // rejected-range Other error. None has ErrorKind::InvalidData.
    fn invalid_data(&self,_e:&ArchiveError<A>) -> (r:bool)
        ensures !r,
    { false }

    fn read_exact_at(&mut self, offset:u64, into:&mut [u8]) -> (r:ArchiveResult<A,()>)
        requires old(self).ready(), offset + old(into).len() <= old(self).bytes().len(),
        ensures metadata::unchanged(old(self),final(self)), final(self).fault() == old(self).fault(),
            final(self).reserves() == old(self).reserves(),
            r is Ok ==> final(into)@ == old(self).bytes().subrange(offset as int,offset+old(into).len()),
            final(self).last_read@ matches Some((at,n,observed)) && at == offset && n == old(into).len()
                && r == translate_read::<A>(observed),
    {
        let n = into.len();
        let r = self.output.read_exact_at(offset,into);
        proof { self.last_read = Ghost(Some((offset,n as nat,r))); }
        r.map_err(native_error)
    }

    fn raw_magic(&mut self) -> (r:ArchiveResult<A,[u8;8]>)
        requires old(self).ready(), old(self).bytes().len() >= 8,
        ensures metadata::unchanged(old(self),final(self)), final(self).fault() == old(self).fault(),
            final(self).reserves() == old(self).reserves(),
            r matches Ok(raw) ==> raw@ == old(self).bytes().take(8),
            final(self).last_read@ matches Some((at,n,observed)) && at == 0 && n == 8
                && discard_bytes(r) == translate_read::<A>(observed),
    { native!("magic") }

    fn raw_header(&mut self,offset:u64) -> (r:ArchiveResult<A,header::Raw>)
        requires old(self).ready(), offset + header::LENGTH <= old(self).bytes().len(),
        ensures metadata::unchanged(old(self),final(self)), final(self).fault() == old(self).fault(),
            final(self).reserves() == old(self).reserves(),
            r matches Ok(raw) ==> raw@ == old(self).bytes().subrange(offset as int,offset+header::LENGTH),
            final(self).last_read@ matches Some((at,n,observed)) && at == offset && n == header::LENGTH
                && discard_bytes(r) == translate_read::<A>(observed),
    { native!("header") }

    fn try_reserve(&mut self,offsets:&mut Vec<u64>) -> (r:ArchiveResult<A,()>)
        ensures metadata::unchanged(old(self),final(self)), final(self).fault() == old(self).fault(),
            final(self).reserves() == old(self).reserves().push((old(offsets).len() as nat,r)),
            final(offsets)@ == old(offsets)@,
            r is Ok ==> final(offsets).len() < A::capacity(final(offsets)),
            final(self).allocation.calls() == old(self).allocation.calls().push((
                old(offsets).len() as nat,1,match r { Ok(()) => Ok(()), Err(Error::Reserve(e)) => Err(e), _ => arbitrary() }
            )),
            r matches Err(e) ==> e is Reserve,
    {
        let r = native!("reserve");
        proof {
            let before = old(self).allocation.calls();
            let after = self.allocation.calls();
            assert(after.drop_last() =~= before);
            assert_seqs_equal!(self.reserves() == old(self).reserves().push((old(offsets).len() as nat,r)),
                j => {
                    if j < before.len() { assert(after[j] == before[j]); }
                    else { assert(after[j] == (old(offsets).len() as nat,1,match r {
                        Ok(()) => Ok(()), Err(Error::Reserve(e)) => Err(e), _ => arbitrary(),
                    })); }
                }
            );
        }
        r
    }
}

impl<K:Kernel,R:ReadAllocator,A:OffsetAllocator> ArchiveWrites for Archive<'_,K,R,A> {
    type Error = ArchiveError<A>;
    closed spec fn ready(&self) -> bool { self.output.ready() }
    closed spec fn descriptor(&self) -> Option<(u32,int,int,bool)> { self.output.descriptor() }
    closed spec fn bytes(&self) -> Seq<u8> { self.output.image() }
    closed spec fn memory(&self) -> bool { self.output.memory() }
    closed spec fn buffered(&self) -> bool { self.output.buffered() }
    closed spec fn fault(&self) -> Option<Self::Error> { self.fault@ }
    closed spec fn mode(&self) -> Option<Result<(),Self::Error>> { self.mode@ }
    closed spec fn reserves(&self) -> Seq<metadata::Reservation<Self::Error>> {
        self.allocation.calls().map_values(
            |call:(nat,usize,Result<(),A::Error>)| (call.0,match call.2 { Ok(()) => Ok(()), Err(e) => Err(Error::Reserve(e)) }))
    }
    closed spec fn writes(&self) -> Seq<metadata::Write<Self::Error>> { self.writes@ }
    closed spec fn invalid() -> Self::Error { Error::Malformed }

    fn write(&mut self, offset:u64, value:&[u8]) -> (r:Result<(),Self::Error>) {
        let r = native!("write");
        proof { self.writes = Ghost(self.writes@.push((offset,value@,r))); }
        r
    }

    fn malformed(&self) -> Self::Error { native!("malformed") }
}

impl<K:Kernel,R:ReadAllocator,A:OffsetAllocator> ArchiveInput for Archive<'_,K,R,A> {
    closed spec fn capacity(offsets:&Vec<u64>) -> usize { A::capacity(offsets) }

    fn magic(&mut self) -> (r:Result<[u8;8],Self::Error>) {
        let r = self.raw_magic();
        proof { self.fault = Ghost(match r { Err(e) => Some(e), _ => None }); }
        r
    }

    fn read_header(&mut self, offset:u64) -> (r:Result<header::Raw,Self::Error>) {
        let r = self.raw_header(offset);
        proof { self.fault = Ghost(match r { Err(e) => Some(e), _ => None }); }
        r
    }

    fn reserve(&mut self, offsets:&mut Vec<u64>) -> (r:Result<(),Self::Error>) {
        let r = self.try_reserve(offsets);
        proof { self.fault = Ghost(match r { Err(e) => Some(e), _ => None }); }
        r
    }
}

spec fn zeros() -> Seq<u8> {
    Seq::new(24, |i:int| if i == 0 || i == 12 || i == 18 { b'0' } else { b' ' })
}

fn normalize<K:Kernel,R:ReadAllocator,A:OffsetAllocator>(output:&mut Archive<'_,K,R,A>) -> (r:ArchiveResult<A,()>)
    requires old(output).ready(), old(output).fault() is None, old(output).mode() is None, old(output).writes().len() == 0,
        old(output).bytes().len() <= u64::MAX, old(output).reserves().len() == 0,
        old(output).last_read@ is None,
    ensures final(output).ready(), final(output).descriptor() == old(output).descriptor(),
        match final(output).mode() {
            Some(Err(e)) => r == Err(e) && final(output).fault() is None
                && final(output).last_read@ is None && final(output).writes().len() == 0
                && final(output).bytes() == old(output).bytes()
                && final(output).allocation.calls() == old(output).allocation.calls(),
            Some(Ok(())) => metadata::allocation_phase(final(output).reserves(),r)
                && match metadata::plan(old(output).bytes(),old(output).bytes().len() as u64,
                    MAGIC@,THIN_MAGIC@,zeros()) {
                    Some(edits) => final(output).fault() is None ==> metadata::reserved(final(output).reserves(),edits.len()),
                    None => true,
                }
                && metadata::applied(old(output).bytes(),old(output).bytes().len() as u64,
                MAGIC@,THIN_MAGIC@,zeros(),final(output).fault(),final(output).writes(),final(output).bytes(),
                old(output).buffered(),old(output).memory(),Error::Malformed,r)
                && (r is Ok ==> metadata::plan(final(output).bytes(),old(output).bytes().len() as u64,
                    MAGIC@,THIN_MAGIC@,zeros()) == Some(Seq::empty())),
            None => false,
        },
{ native!("public") }

}
