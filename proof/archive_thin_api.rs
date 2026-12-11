//! Connect the caller's positioned reader to the pinned archive parser.
use super::{Archive, MAGIC_SIZE, THIN_MAGIC};
use crate::index::{Indexed, Table, TableIo as _};
use crate::thin::pinned_object as object;
use crate::{header, index, layout, thin};
use std::collections::HashSet;
use vstd::{prelude::*, std_specs::hash};

verus! {

type Key = [u8;16];

enum Error<E,F> { Read(E), Reserve(F), Malformed }

fn size_error<E,F>(_:core::num::TryFromIntError) -> (r:Error<E,F>)
    ensures r == Error::Malformed,
{ Error::Malformed }

fn read_error<E,F>(error:E) -> (r:Error<E,F>)
    ensures r == Error::Read(error),
{ Error::Read(error) }

fn reserve_error<E,F>(error:F) -> (r:Error<E,F>)
    ensures r == Error::Reserve(error),
{ Error::Reserve(error) }

// These are the return-value contracts of the allocator leaves. Reservations
// preserve values and do not allocate on the later insert/push/resize they admit.
trait Allocation {
    type Failure;
    spec fn vector_room<T>(&self, data:&Vec<T>) -> nat;
    spec fn key_room(&self, data:&HashSet<Key>) -> nat;
    spec fn available(&self) -> bool;
    fn vector<T>(&self, data:&mut Vec<T>, additional:usize, exact:bool)
        -> (r:Result<(),Self::Failure>)
        ensures final(data)@ == old(data)@, self.available() ==> r is Ok,
            r is Ok ==> self.vector_room(final(data)) >= additional;
    fn keys(&self, data:&mut HashSet<Key>, additional:usize) -> (r:Result<(),Self::Failure>)
        ensures final(data)@ == old(data)@, self.available() ==> r is Ok,
            hash::hash_set_wf(old(data)) ==> hash::hash_set_wf(final(data)),
            r is Ok ==> self.key_room(final(data)) >= additional;
    fn resize(&self, data:&mut Vec<u8>, count:usize, byte:u8)
        requires old(data).len() == 0, count <= self.vector_room(old(data)),
        ensures final(data)@ == Seq::new(count as nat, |_| byte);
}

#[verifier::prophetic]
spec fn stable<R:FnMut(u64,&mut [u8])->Result<(),E>,E>(
    states:ISet<R>, image:Seq<u8>, reliable:bool,
) -> bool {
    &&& forall|cb:&mut R, at:u64, buf:&mut [u8]| #[trigger] cb.requires((at,buf))
    &&& forall|cb:&mut R, at:u64, buf:&mut [u8], r:Result<(),E>|
        #[trigger] cb.ensures((at,buf),r) && states.contains(*cb) && 8 <= at && at as int + buf@.len() <= image.len()
        && buf@ == Seq::new(buf@.len(), |_| 0u8)
        ==> states.contains(*final(cb)) && (reliable ==> r is Ok) &&
            (r is Ok ==> index::located(image,at as int,final(buf)@) && final(buf)@.len() == buf@.len())
}

#[verifier::reject_recursive_types(R)]
struct Thin<R,A:Allocation,E> {
    archive:Archive<R>,
    alloc:A,
    states:Ghost<ISet<R>>,
    snapshot:Ghost<Seq<u8>>,
    reliable:Ghost<bool>,
    observed:Ghost<Seq<index::Read<Error<E,A::Failure>>>>,
}

impl<R:FnMut(u64,&mut [u8])->Result<(),E>,A:Allocation,E> Thin<R,A,E> {
    // Witness the table invocation by the actual closure's pre/post state.
    fn table_bytes(&mut self, at:u64, buf:&mut [u8]) -> (r:Result<(),E>)
        requires old(self).ready(), 8 <= at, at as int + old(buf)@.len() <= old(self).image().len(),
            old(buf)@ == Seq::new(old(buf)@.len(), |_| 0u8),
        ensures final(self).ready(), final(self).image() == old(self).image(),
            final(self).archive.size == old(self).archive.size, final(self).archive.thin == old(self).archive.thin,
            final(self).resources_available() == old(self).resources_available(),
            final(self).states == old(self).states, final(self).reliable == old(self).reliable,
            final(self).history() == old(self).history().push(index::Read::Table(at,old(buf).len() as u64,
                match r {Ok(()) => Ok(()),Err(e) => Err(Error::Read(e))})) ,
            old(self).reliable@ ==> r is Ok,
            r is Ok ==> index::located(old(self).image(),at as int,final(buf)@) && final(buf)@.len() == old(buf)@.len(),
    {
        let ghost before = self.archive.read;
        let actual = &mut self.archive.read;
        let result = layout::fill_buffer(actual,at,buf);
        proof {
            let (cb,slot) = choose|cb:&mut R,slot:&mut[u8]| #[trigger] cb.ensures((at,slot),result)
                && *cb == before && *final(cb) == self.archive.read
                && slot@ == old(buf)@ && final(slot)@ == buf@;
            assert(stable(self.states@,self.image(),self.reliable@));
            assert(self.states@.contains(*cb));
            assert(at as int + slot@.len() <= self.image().len());
            assert(self.states@.contains(*final(cb)));
            let reply = match &result { Ok(()) => Ok(()), Err(e) => Err(Error::Read(*e)) };
            self.observed = Ghost(self.observed@.push(index::Read::Table(at,old(buf).len() as u64,reply)));
        }
        result
    }

    fn read_table(&mut self, start:u64, size:u64) -> (r:Result<Vec<u8>,Error<E,A::Failure>>)
        requires old(self).ready(), 8 <= start,
        ensures final(self).ready(), final(self).image() == old(self).image(),
            match r {
                Ok(_) if size > 0 => final(self).history() == old(self).history().push(index::Read::Table(start,size,Ok(()))),
                Err(Error::Read(e)) => size > 0 && final(self).history() == old(self).history().push(index::Read::Table(start,size,Err(Error::Read(e)))),
                _ => final(self).history() == old(self).history(),
            },
            r matches Ok(bytes) ==> bytes.len() == size && index::located(old(self).image(), start as int, bytes@),
            old(self).resources_available() && size <= usize::MAX && start as int + size <= old(self).image().len() ==> r is Ok,
    { native!("table") }

    fn visit<V:FnMut(&[u8])>(&mut self, visit:&mut V) -> (r:Result<(),Error<E,A::Failure>>)
        requires old(self).archive.size >= 8, hash::obeys_key_model::<Key>(),
            old(self).archive.thin ==> old(self).ready() && old(self).image().take(8) == THIN_MAGIC@,
            forall|cb:&mut V,name:&[u8]| #[trigger] cb.requires((name,)),
        ensures !old(self).archive.thin ==> *final(self) == *old(self) && *final(visit) == *old(visit),
            old(self).archive.thin ==> thin::visit_reads(old(self).image(),8,old(self).archive.size,old(self).history(),final(self).history()),
            old(self).archive.thin && old(self).resources_available() && old(self).archive.size <= usize::MAX && r is Err
                ==> r == Err(Error::Malformed),
            old(self).archive.thin && r is Ok ==> (thin::required_table(old(self).image(),8,old(self).archive.size) matches Some(region) ==>
                final(self).history().last() == index::Read::Table(region.start,region.size,Ok(()))),
            index::propagated(old(self).read_errors(),final(self).read_errors(),r),
            exists|paths:Seq<Seq<u8>>| #[trigger] thin::path_calls(*old(visit),paths,*final(visit)) &&
                if old(self).archive.thin {
                    &&& thin::finished::<Self>(old(self).image(),8,old(self).archive.size,paths,r is Ok,old(self).resources_available())
                    &&& paths.len() > 0 && r is Err ==> r == Err(Error::Malformed)
                } else { r is Ok && paths.len() == 0 },
    { native!("thin") }
}

impl<R:FnMut(u64,&mut [u8])->Result<(),E>,A:Allocation,E> index::TableIo for Thin<R,A,E> {
    type Error = Error<E,A::Failure>;

    closed spec fn image(&self) -> Seq<u8> { self.snapshot@ }
    #[verifier::prophetic]
    closed spec fn ready(&self) -> bool {
        &&& self.image().len() == self.archive.size
        &&& self.states@.contains(self.archive.read)
        &&& stable(self.states@,self.image(),self.reliable@)
    }
    closed spec fn resources_available(&self) -> bool { self.reliable@ && self.alloc.available() }
    closed spec fn history(&self) -> Seq<index::Read<Self::Error>> { self.observed@ }

    fn read(&mut self, start:u64, len:u64) -> (r:Result<Vec<u8>,Self::Error>) {
        let result = self.read_table(start,len);
        proof {
            if let Err(e) = &result {
                if self.observed@ == old(self).observed@ {
                    self.observed = Ghost(self.observed@.push(index::Read::Unissued(*e)));
                }
            }
            if self.observed@ != old(self).observed@ {
                index::observed(old(self).observed@,self.observed@.last());
            }
        }
        result
    }
}

impl<R:FnMut(u64,&mut [u8])->Result<(),E>,A:Allocation,E> thin::Source for Thin<R,A,E> {
    type Object<'a> = object::Parsed<'a>;
    closed spec fn thin_magic() -> Seq<u8> { THIN_MAGIC@ }
    closed spec fn malformed_error() -> Self::Error { Error::Malformed }
    closed spec fn key_room(&self, set:&HashSet<Key>) -> nat { self.alloc.key_room(set) }
    closed spec fn header_room(&self, vec:&Vec<Indexed>) -> nat { self.alloc.vector_room(vec) }

    closed spec fn candidates(image:Seq<u8>, size:u64, headers:Seq<Indexed>, start:u64, table:Seq<u8>) -> spec_fn(u64)->Option<Seq<u8>> {
        object::names_at(image,size,headers,start,table)
    }
    closed spec fn object_accepts(image:Seq<u8>, size:u64, headers:Seq<Indexed>, start:u64, table:Seq<u8>) -> bool {
        object::accepts(image,size,headers,start,table)
    }

    fn parse<'a>(&self,size:u64,headers:&'a [Indexed],table:&'a Table) -> (r:Option<Self::Object<'a>>) {
        native!("parse")
    }

    fn reserve_key(&self, seen:&mut HashSet<Key>) -> (r:Result<(),Self::Error>) {
        native!("reserve_key")
    }

    fn reserve(&self, headers:&mut Vec<Indexed>) -> (r:Result<(),Self::Error>) {
        native!("reserve")
    }

    fn read_header(&mut self, offset:u64) -> (r:Result<header::Raw,Self::Error>) {
        let ghost initial = self.archive.read;
        let result = native!("read_header");
        proof {
            let (cb,buf,reply) = choose|cb:&mut R,buf:&mut[u8],reply:Result<(),E>|
                #[trigger] cb.ensures((offset,buf),reply) && *cb == initial && *final(cb) == self.archive.read
                && buf@ == Seq::<u8>::new(header::LENGTH as nat,|_| 0u8)
                && match (reply,result) {
                    (Ok(()),Ok(raw)) => final(buf)@ == raw@,
                    (Err(e),Err(returned)) => returned == e,
                    _ => false,
                };
            assert(stable(self.states@,self.image(),self.reliable@));
            assert(self.states@.contains(*cb));
            assert(offset as int + buf@.len() <= self.image().len());
            assert(self.states@.contains(*final(cb)));
            let reply = match &result {Ok(_) => Ok(()),Err(e) => Err(Error::Read(*e))};
            let event = index::Read::Header(offset,reply);
            index::observed(self.observed@,event);
            self.observed = Ghost(self.observed@.push(event));
        }
        result.map_err(read_error)

    }

    fn malformed(&self) -> (r:Self::Error) { native!("malformed") }
}
}
