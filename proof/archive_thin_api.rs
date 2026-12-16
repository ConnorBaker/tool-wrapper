//! Connect the caller's positioned reader to the archive reader contract.
use crate::archive_read::{Archive, MAGIC_SIZE, table_length};
use crate::header::THIN_MAGIC;
use crate::index::{Indexed, Reader as _, Request, Table};
use crate::thin::Members as _;
use crate::{header, index, layout, slice::MemoryViews, thin};
use std::collections::HashSet;
use vstd::prelude::*;

verus! {

type Key = [u8; 16];

enum Error<E,F,K> { Read(E), Reserve(F), KeyReserve(K), Malformed }

// The dependency observes the sparse snapshot, then may lend a name for a
// physical member offset. `Members` specifies each such observation.
type Candidates = spec_fn(u64) -> Option<Seq<u8>>;

trait ObjectReader {
    type Parsed<'a>: thin::Members;

    spec fn read_archive(image:Seq<u8>, size:u64, headers:Seq<Indexed>, start:u64, table:Seq<u8>)
        -> Option<Candidates>;

    fn parse<'a>(size:u64, headers:&'a [Indexed], table:&'a Table, image:Ghost<Seq<u8>>)
        -> (r:Option<Self::Parsed<'a>>)
        requires image@.len() == size, 8 <= size, image@.take(8) == THIN_MAGIC@,
            index::ordered(headers@), index::headers_located(image@,headers@),
            index::located(image@,table.start as int,table.bytes@),
        ensures match (r,Self::read_archive(image@,size,headers@,table.start,table.bytes@)) {
            (None,None) => true,
            (Some(archive),Some(candidates)) => archive.candidates() == candidates,
            _ => false,
        };
}

fn read_error<E,F,L>(error:E) -> (r:Error<E,F,L>)
    ensures r == Error::Read(error),
{ Error::Read(error) }

fn reserve_error<E,F,L>(error:F) -> (r:Error<E,F,L>)
    ensures r == Error::Reserve(error),
{ Error::Reserve(error) }

fn key_reserve_error<E,F,L>(error:L) -> (r:Error<E,F,L>)
    ensures r == Error::KeyReserve(error),
{ Error::KeyReserve(error) }

// Vector allocation preserves initialized values and admits the following resize or push.
trait Allocation: index::NameStorage {
    type Failure;
    type KeyFailure;

    spec fn keys_ready(&self, seen:&HashSet<Key>) -> bool;
    spec fn key_room(&self, seen:&HashSet<Key>) -> nat;
    spec fn key_limit(&self) -> nat;

    fn new_keys(&self) -> (r:HashSet<Key>)
        ensures self.keys_ready(&r), r@ == Set::<Key>::empty();

    fn reserve_keys(&self, seen:&mut HashSet<Key>, additional:usize) -> (r:Result<(),Self::KeyFailure>)
        requires self.keys_ready(old(seen)), additional <= 1,
        ensures final(seen)@ == old(seen)@, self.keys_ready(final(seen)),
            r is Ok ==> self.key_room(final(seen)) >= additional,
            old(seen)@.len() + additional <= self.key_limit() ==> r is Ok;

    fn insert_reserved(&self, seen:&mut HashSet<Key>, key:Key) -> (fresh:bool)
        requires self.keys_ready(old(seen)), self.key_room(old(seen)) >= 1,
        ensures self.keys_ready(final(seen)), final(seen)@ == old(seen)@.insert(key),
            fresh == !old(seen)@.contains(key);
    spec fn vector_room<T>(&self, data:&Vec<T>) -> nat;
    spec fn vector_limit<T>(&self) -> nat;
    fn vector<T>(&self, data:&mut Vec<T>, additional:usize, exact:bool)
        -> (r:Result<(),Self::Failure>)
        ensures final(data)@ == old(data)@, old(data)@.len() + additional <= self.vector_limit::<T>() ==> r is Ok,
            r is Ok ==> self.vector_room(final(data)) >= additional;
    fn resize(&self, data:&mut Vec<u8>, count:usize, byte:u8)
        requires old(data).len() == 0, count <= self.vector_room(old(data)),
        ensures final(data)@ == Seq::new(count as nat, |_| byte);

    // A Vec's mutable slice keeps the allocation across one reader call.
    fn request(at:u64, data:&mut Vec<u8>) -> (r:(u64,&mut [u8]))
        ensures r.0 == at, r.1@ == old(data)@, final(r.1)@ == final(data)@,
            Self::destination(r.1) == Self::allocation(old(data)),
            Self::allocation(old(data)) == Self::allocation(final(data));
}

#[verifier::prophetic]
spec fn stable<R:FnMut(u64,&mut [u8])->Result<(),E>,E>(
    states:ISet<R>, image:Seq<u8>, reliable:bool,
) -> bool {
    let request = |cb:R, at:u64, buf:Seq<u8>| states.contains(cb) && 8 <= at &&
        0 < buf.len() && at as int + buf.len() <= image.len() && buf == Seq::new(buf.len(), |_| 0u8);
    &&& forall|cb:&mut R, at:u64, buf:&mut [u8]| request(*cb,at,buf@) ==> #[trigger] cb.requires((at,buf))
    &&& forall|cb:&mut R, at:u64, buf:&mut [u8], r:Result<(),E>|
        #[trigger] cb.ensures((at,buf),r) && request(*cb,at,buf@)
        ==> states.contains(*final(cb)) && (reliable ==> r is Ok) &&
            (r is Ok ==> index::located(image,at as int,final(buf)@) && final(buf)@.len() == buf@.len())
}

// Every history event accounts for the caller's reader state, including
// its last, possibly failing call. An unissued request leaves it intact.
#[verifier::prophetic]
spec fn call<R:FnMut(u64,&mut [u8])->Result<(),E>,E,A:Allocation>(
    before:R, after:R, image:Seq<u8>, at:u64, len:nat, reply:Result<(),Error<E,A::Failure,A::KeyFailure>>, table:Option<Vec<u8>>,
) -> bool {
    exists|cb:&mut R,buf:&mut[u8],raw:Result<(),E>| #[trigger] cb.ensures((at,buf),raw) &&
        *cb == before && *final(cb) == after && buf@ == Seq::new(len,|_| 0u8) &&
        match (raw,reply) {
            (Ok(()),Ok(())) => final(buf)@.len() == len && index::located(image,at as int,final(buf)@) &&
                (table matches Some(bytes) ==> final(buf)@ == bytes@ &&
                    A::destination(buf) == A::allocation(&bytes)),
            (Err(e),Err(Error::Read(returned))) => returned == e,
            _ => false,
        }
}

#[verifier::prophetic]
spec fn step<R:FnMut(u64,&mut [u8])->Result<(),E>,E,A:Allocation>(
    before:R, after:R, image:Seq<u8>, event:index::Read<Error<E,A::Failure,A::KeyFailure>>,
) -> bool {
    match event {
        index::Read::Header(at,r) => call::<R,E,A>(before,after,image,at,header::LENGTH as nat,r,None),
        index::Read::Table(at,len,r) => call::<R,E,A>(before,after,image,at,len as nat,index::report(r),r.ok()),
        index::Read::Unissued(site,error) => before == after && match (site,error) {
            (Request::Key,Error::KeyReserve(_)) | (Request::Header | Request::Table,Error::Reserve(_)) => true,
            (Request::Bounds(at,len),Error::Malformed) => len > usize::MAX || at as int + len > image.len(),
            _ => false,
        },
    }
}

#[verifier::prophetic]
spec fn reader_calls<R:FnMut(u64,&mut [u8])->Result<(),E>,E,A:Allocation>(
    initial:R, last:R, image:Seq<u8>, prior:Seq<index::Read<Error<E,A::Failure,A::KeyFailure>>>, events:Seq<index::Read<Error<E,A::Failure,A::KeyFailure>>>,
) -> bool
    decreases events.len(),
{
    if events.len() <= prior.len() { prior == events && initial == last }
    else { exists|before:R| #[trigger] step::<R,E,A>(before,last,image,events.last())
        && reader_calls::<R,E,A>(initial,before,image,prior,events.drop_last()) }
}

#[verifier::reject_recursive_types(R)]
struct Thin<R,A:Allocation,E> {
    archive:Archive<R>,
    alloc:A,
    states:Ghost<ISet<R>>,
    snapshot:Ghost<Seq<u8>>,
    reliable:Ghost<bool>,
    observed:Ghost<Seq<index::Read<Error<E,A::Failure,A::KeyFailure>>>>,
}

impl<R:FnMut(u64,&mut [u8])->Result<(),E>,A:Allocation,E> Thin<R,A,E> {
    proof fn extend(&self, before:&Self, event:index::Read<Error<E,A::Failure,A::KeyFailure>>)
        requires self.ready(), self.image()==before.image(),
            self.history() == before.history().push(event),
            step::<R,E,A>(before.archive.read,self.archive.read,self.image(),event),
        ensures index::retained(before,self),
    {
        assert(self.history().drop_last() =~= before.history());
        assert forall|p:&Self| #[trigger] before.follows(p) implies self.follows(p) by {
            reveal_with_fuel(reader_calls,2);
            assert(p.history().len() <= before.history().len());
            assert(reader_calls::<R,E,A>(p.archive.read,before.archive.read,self.image(),p.history(),self.history().drop_last()));
            assert(step::<R,E,A>(before.archive.read,self.archive.read,self.image(),self.history().last()));
            assert(exists|previous:R| #[trigger] step::<R,E,A>(previous,self.archive.read,self.image(),self.history().last())
                && reader_calls::<R,E,A>(p.archive.read,previous,self.image(),p.history(),self.history().drop_last()));
        }
    }

    // Observe a refusal before io::Error::other wraps the allocator's cause.
    fn vector<T>(&mut self, data:&mut Vec<T>, additional:usize, exact:bool)
        -> (r:Result<(),A::Failure>)
        requires old(self).ready(),
        ensures index::reservation(old(self),final(self),if exact {Request::Table} else {Request::Header},
                match r {Ok(()) => Ok(()), Err(e) => Err(Error::Reserve(e))}),
            final(data)@ == old(data)@,
            old(data)@.len() + additional <= old(self).alloc.vector_limit::<T>() ==> r is Ok,
            r is Ok ==> final(self).alloc.vector_room(final(data)) >= additional,
    {
        let result = self.alloc.vector(data,additional,exact);
        proof {
            if let Err(e) = &result {
                let event = index::Read::Unissued(if exact {Request::Table} else {Request::Header},Error::Reserve(*e));
                index::observed(self.history(),event);
                self.observed = Ghost(self.observed@.push(event));
                self.extend(old(self),event);
            }
        }
        result
    }

    fn reserve_key(&mut self, seen:&mut HashSet<Key>, additional:usize)
        -> (r:Result<(),A::KeyFailure>)
        requires old(self).ready(), old(self).alloc.keys_ready(old(seen)), additional <= 1,
        ensures old(self).alloc == final(self).alloc,
            final(seen)@ == old(seen)@, final(self).alloc.keys_ready(final(seen)),
            r is Ok ==> final(self).alloc.key_room(final(seen)) >= additional,
            old(seen)@.len() + additional <= old(self).alloc.key_limit() ==> r is Ok,
            index::reservation(old(self),final(self),Request::Key,
                match r {Ok(()) => Ok(()), Err(e) => Err(Error::KeyReserve(e))}),
    {
        let result = self.alloc.reserve_keys(seen,additional);
        proof {
            if let Err(e) = &result {
                let event = index::Read::Unissued(Request::Key,Error::KeyReserve(*e));
                index::observed(self.history(),event);
                self.observed = Ghost(self.observed@.push(event));
                self.extend(old(self),event);
            }
        }
        result
    }

    // Witness the table invocation by the actual closure's pre/post state.
    fn table_bytes(&mut self, at:u64, buf:&mut Vec<u8>) -> (r:Result<(),E>)
        requires old(self).ready(), 8 <= at, 0 < old(buf)@.len(), at as int + old(buf)@.len() <= old(self).image().len(),
            old(buf)@ == Seq::new(old(buf)@.len(), |_| 0u8),
        ensures index::retained(old(self),final(self)),
            final(self).archive.size == old(self).archive.size, final(self).archive.thin == old(self).archive.thin,
            final(self).resources_available() == old(self).resources_available(),
            final(self).states == old(self).states, final(self).reliable == old(self).reliable,
            A::allocation(old(buf)) == A::allocation(final(buf)),
            final(self).history() == old(self).history().push(index::Read::Table(at,old(buf).len() as u64,
                match r {Ok(()) => Ok(*final(buf)),Err(e) => Err(Error::Read(e))})),
            old(self).reliable@ ==> r is Ok,
            r is Ok ==> index::located(old(self).image(),at as int,final(buf)@) && final(buf)@.len() == old(buf)@.len(),
    {
        let ghost before = self.archive.read;
        let actual = &mut self.archive.read;
        let result = layout::fill_buffer(actual,A::request(at,buf));
        proof {
            let (cb,slot) = choose|cb:&mut R,slot:&mut[u8]| #[trigger] cb.ensures((at,slot),result)
                && *cb == before && *final(cb) == self.archive.read
                && slot@ == old(buf)@ && final(slot)@ == buf@ && A::destination(slot) == A::allocation(buf);
            assert(stable(self.states@,self.image(),self.reliable@));
            assert(self.states@.contains(*cb));
            assert(at as int + slot@.len() <= self.image().len());
            assert(self.states@.contains(*final(cb)));
            let reply = match &result { Ok(()) => Ok(*buf), Err(e) => Err(Error::Read(*e)) };
            let event = index::Read::Table(at,old(buf).len() as u64,reply);
            self.observed = Ghost(self.observed@.push(event));
            assert(call::<R,E,A>(before,self.archive.read,self.image(),at,old(buf).len() as nat,index::report(reply),reply.ok()));
            assert(step::<R,E,A>(before,self.archive.read,self.image(),event));
            self.extend(old(self),event);
        }
        result
    }

    fn read_table(&mut self, start:u64, size:u64) -> (r:Result<Vec<u8>,Error<E,A::Failure,A::KeyFailure>>)
        requires old(self).ready(), 8 <= start,
        ensures index::retained(old(self),final(self)),
            match r {
                Ok(bytes) if size > 0 => final(self).history() == old(self).history().push(index::Read::Table(start,size,Ok(bytes))),
                Err(Error::Read(e)) => size > 0 && final(self).history() == old(self).history().push(index::Read::Table(start,size,Err(Error::Read(e)))),
                Err(Error::Reserve(e)) => final(self).history() == old(self).history().push(index::Read::Unissued(Request::Table,Error::Reserve(e))),
                Err(Error::KeyReserve(_)) => false,
                Err(Error::Malformed) => final(self).history() == old(self).history() &&
                    (size > usize::MAX || start as int + size > old(self).image().len()),
                Ok(_) => final(self).history() == old(self).history(),
            },
            r matches Ok(bytes) ==> bytes.len() == size && index::located(old(self).image(), start as int, bytes@),
            old(self).resources_available() && size <= usize::MAX && start as int + size <= old(self).image().len() ==> r is Ok,
    {
        let Some(len) = table_length(self.archive.size,start,size) else { return Err(Error::Malformed); };
        let mut bytes = Vec::new();
        self.vector(&mut bytes,len,true).map_err(reserve_error)?;
        self.alloc.resize(&mut bytes,len,0);
        if len > 0 {
            self.table_bytes(start,&mut bytes).map_err(read_error)?;
        } else {
            assert(self.image().subrange(start as int,start as int) =~= bytes@);
        }
        Ok(bytes)
    }
}

impl<R:FnMut(u64,&mut [u8])->Result<(),E>,A:Allocation + ObjectReader,E> Thin<R,A,E> {
    fn visit<V:FnMut(index::Name<'_>)>(&mut self, visit:&mut V) -> (r:Result<(),Error<E,A::Failure,A::KeyFailure>>)
        requires old(self).archive.size >= 8,
            old(self).archive.thin ==> old(self).ready() && old(self).image().take(8) == THIN_MAGIC@,
            old(self).archive.thin ==> thin::accepts_paths::<V>(),
        ensures final(self).archive.size == old(self).archive.size, final(self).archive.thin == old(self).archive.thin,
            thin::outcome(old(self),final(self),8,old(self).archive.size,old(self).archive.thin,*old(visit),*final(visit),r),
            old(self).archive.thin ==> final(self).follows(old(self)),
    {
        proof { assert(self.follows(old(self))); }
        thin::visit(self,MAGIC_SIZE,self.archive.size,self.archive.thin,visit)
    }
}

impl<R:FnMut(u64,&mut [u8])->Result<(),E>,A:Allocation,E> index::Reader for Thin<R,A,E> {
    type Error = Error<E,A::Failure,A::KeyFailure>;

    #[verifier::prophetic]
    closed spec fn follows(&self, prior:&Self) -> bool {
        reader_calls::<R,E,A>(prior.archive.read,self.archive.read,self.image(),prior.history(),self.history())
    }
    closed spec fn image(&self) -> Seq<u8> { self.snapshot@ }
    #[verifier::prophetic]
    closed spec fn ready(&self) -> bool {
        &&& self.archive.thin && self.image().len() == self.archive.size
        &&& self.states@.contains(self.archive.read)
        &&& stable(self.states@,self.image(),self.reliable@)
    }
    closed spec fn resources_available(&self) -> bool {
        let bytes = self.image().len();
        &&& self.reliable@
        &&& bytes <= 8 + self.alloc.vector_limit::<u8>()
        &&& !thin::room_for_next(bytes,self.alloc.vector_limit::<Indexed>())
        &&& !thin::room_for_next(bytes,self.alloc.key_limit())
    }
    closed spec fn history(&self) -> Seq<index::Read<Self::Error>> { self.observed@ }
}

impl<R:FnMut(u64,&mut [u8])->Result<(),E>,A:Allocation,E> index::TableIo for Thin<R,A,E> {
    type Placement = A;

    fn read(&mut self, start:u64, len:u64) -> (r:Result<Vec<u8>,Self::Error>) {
        let result = self.read_table(start,len);
        proof {
            let before = *self;
            if let Err(e) = &result {
                if self.observed@ == old(self).observed@ {
                    let event = index::Read::Unissued(Request::Bounds(start,len),*e);
                    self.observed = Ghost(self.observed@.push(event));
                    self.extend(&before,event);
                }
            }
            if self.observed@ != old(self).observed@ {
                index::observed(old(self).observed@,self.observed@.last());
            }
        }
        result
    }
}

impl<R:FnMut(u64,&mut [u8])->Result<(),E>,A:Allocation + ObjectReader,E> thin::Source for Thin<R,A,E> {
    type Object<'a> = A::Parsed<'a>;
    closed spec fn thin_magic() -> Seq<u8> { THIN_MAGIC@ }
    closed spec fn malformed_error() -> Self::Error { Error::Malformed }
    closed spec fn header_room(&self, vec:&Vec<Indexed>) -> nat { self.alloc.vector_room(vec) }
    closed spec fn keys_ready(&self, seen:&HashSet<Key>) -> bool { self.alloc.keys_ready(seen) }

    closed spec fn candidates(image:Seq<u8>, size:u64, headers:Seq<Indexed>, start:u64, table:Seq<u8>) -> spec_fn(u64)->Option<Seq<u8>> {
        match A::read_archive(image,size,headers,start,table) {
            Some(candidates) => candidates,
            None => |_:u64| None,
        }
    }
    closed spec fn object_accepts(image:Seq<u8>, size:u64, headers:Seq<Indexed>, start:u64, table:Seq<u8>) -> bool {
        A::read_archive(image,size,headers,start,table) is Some
    }

    fn parse<'a>(&self,size:u64,headers:&'a [Indexed],table:&'a Table) -> (r:Option<Self::Object<'a>>) {
        A::parse(size,headers,table,self.snapshot)
    }

    fn new_seen(&self) -> (r:HashSet<Key>) { self.alloc.new_keys() }

    fn remember(&mut self, seen:&mut HashSet<Key>, key:Key) -> (r:Result<bool,Self::Error>) {
        self.reserve_key(seen,1).map_err(key_reserve_error)?;
        let fresh = self.alloc.insert_reserved(seen,key);
        proof { assert forall|k:Key| k@ == key@ implies #[trigger] seen@.contains(k) by { assert(k =~= key); } }
        Ok(fresh)
    }

    fn reserve(&mut self, headers:&mut Vec<Indexed>) -> (r:Result<(),Self::Error>) {
        self.vector(headers,1,false).map_err(reserve_error)
    }

    fn read_header(&mut self, offset:u64) -> (r:Result<header::Raw,Self::Error>) {
        let ghost initial = self.archive.read;
        let result = layout::read_header(&mut self.archive.read,offset);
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
            assert(call::<R,E,A>(initial,self.archive.read,self.image(),offset,header::LENGTH as nat,reply,None));
            assert(step::<R,E,A>(initial,self.archive.read,self.image(),event));
            self.extend(old(self),event);
        }
        result.map_err(read_error)

    }

    fn malformed(&self) -> (r:Self::Error) { Error::Malformed }
}
}
