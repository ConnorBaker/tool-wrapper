//! Cap conservation in the pinned std Read implementations for Take.

use crate::response_diagnostic::{Category, IoDiagnostic, simple_round_trip};
use vstd::prelude::*;

verus! {

// The native read and the collector share one receipt, including the
// actual descriptor, extent offered, capped argument and returned bytes.
pub(super) struct Transfer<E> {
    pub(super) fd: i32,
    pub(super) available: usize,
    pub(super) count: usize,
    pub(super) reply: Result<Seq<u8>,E>,
}

impl<E> Transfer<E> {
    pub(super) open spec fn bytes(self)->Seq<u8> {
        match self.reply { Ok(bytes)=>bytes,Err(_)=>Seq::empty() }
    }

    pub(super) open spec fn fits<R:Reader<Error=E>>(self, source:&R, prior:Seq<Self>)->bool where E:IoDiagnostic {
        &&& self.fd==source.fd() && self.count==requested(self.available) && self.count>0
        &&& collected(prior).len()+self.available<=R::ceiling(source.scope())
        &&& self.bytes().len()<=self.count
        &&& self.reply matches Err(e) ==> e.raw_errno() is Some
    }

    pub(super) open spec fn returned(self, raw:i64)->bool {
        match self.reply {
            Ok(bytes) => bytes.len()==raw && bytes.len()<=self.count,
            Err(_) => raw == -1,
        }
    }
}

// A positive EOF probe must reach Linux with a positive count.
pub(super) open spec fn requested(capacity: usize) -> usize {
    if capacity <= i64::MAX as usize { capacity } else { i64::MAX as usize }
}

// A cursor view represents the remaining extent and the initialized prefix
// committed by the reader. The memory implementation of the borrow is trusted.
pub(super) struct Cursor {
    pub(super) available: usize,
    pub(super) used: usize,
    pub(super) initialized: bool,
    pub(super) bytes: Ghost<Seq<u8>>,
}

impl Cursor {
    pub(super) open spec fn valid(&self) -> bool {
        self.bytes@.len() == self.used && self.available + self.used <= usize::MAX
    }

    fn empty(available: usize) -> (r: Self)
        ensures r.valid(), r.available == available, r.used == 0,
    { Cursor { available, used: 0, initialized: false, bytes: Ghost(Seq::empty()) } }

    pub(super) fn capacity(&self) -> (n: usize) ensures n == self.available, { self.available }

    fn written(&self) -> (n: usize) ensures n == self.used, { self.used }

    fn len(&self) -> (n: usize) ensures n == self.used, { self.used }

    fn is_init(&self) -> bool { self.initialized }

    fn subcursor(&self, limit: usize) -> (sub: Self)
        requires limit <= self.available,
        ensures sub.valid(), sub.available == limit, sub.bytes@ == Seq::<u8>::empty(),
    {
        Cursor { available: limit, used: 0, initialized: false, bytes: Ghost(Seq::empty()) }
    }

    fn initialize_tail(&mut self, limit: usize)
        requires limit <= old(self).available,
        ensures *final(self) == *old(self),
    {}

    fn set_init(&mut self)
        ensures final(self).valid() == old(self).valid(),
            final(self).available == old(self).available,
            final(self).used == old(self).used, final(self).bytes == old(self).bytes,
    {
        self.initialized = true;
    }

    pub(super) fn advance(&mut self, n: usize, Ghost(bytes): Ghost<Seq<u8>>)
        requires old(self).valid(), n <= old(self).available,
            bytes.len() == n,
        ensures final(self).valid(), final(self).used == old(self).used + n,
            final(self).available + n == old(self).available,
            final(self).bytes@ == old(self).bytes@ + bytes,
    {
        self.available -= n;
        include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/cursor_advance.rs"));
        self.bytes = Ghost(self.bytes@ + bytes);
    }
}

pub(super) closed spec fn collected<E>(history: Seq<Transfer<E>>) -> Seq<u8>
    decreases history.len(),
{
    if history.len() == 0 { Seq::empty() }
    else { collected(history.drop_last()) + history.last().bytes() }
}

// A stable file constrains each successful Linux reply from the rewind
// onwards. Earlier transfers need not be from this file. Errors add no bytes.
pub(super) open spec fn stable<E>(prior:Seq<Transfer<E>>,calls:Seq<Transfer<E>>,image:Seq<u8>) -> bool {
    forall|i:int| prior.len()<=i<calls.len() ==> {
        let row=#[trigger] calls[i];
        let at=collected(calls.take(i)).len()-collected(prior).len();
        row.reply matches Ok(bytes) ==> {
            &&& at+bytes.len()<=image.len() && bytes==image.subrange(at,at+bytes.len())
            &&& row.count>0 && bytes.len()==0 ==> at==image.len()
        }
    }
}

pub(super) proof fn prefix<E>(prior:Seq<Transfer<E>>,calls:Seq<Transfer<E>>,image:Seq<u8>,end:int)
    requires prior.is_prefix_of(calls),stable(prior,calls,image),prior.len()<=end<=calls.len(),
    ensures ({
        let total=collected(calls.take(end));
        let len=total.len()-collected(prior).len();
        &&& 0<=len<=image.len() && total==collected(prior)+image.take(len)
        &&& prior.len()<end && calls[end-1].count>0 && calls[end-1].reply==Ok(Seq::empty())
            ==> len==image.len()
    }),
    decreases end,
{
    if end==prior.len() {
        assert(calls.take(end) =~= prior);
    } else {
        let prev=calls.take(end-1);
        let row=calls[end-1];
        prefix(prior,calls,image,end-1);
        let at=collected(prev).len()-collected(prior).len();
        assert(calls.take(end) =~= prev.push(row));
        collected_push(prev,row);
        assert(image.take(at)+row.bytes() =~= image.take(at+row.bytes().len()));
        assert(collected(calls.take(end)) =~= collected(prior)+image.take(at+row.bytes().len()));
    }
}

broadcast proof fn collected_push<E>(history: Seq<Transfer<E>>, call: Transfer<E>)
    ensures #[trigger] collected(history.push(call)) == collected(history) + call.bytes(),
{
    reveal_with_fuel(collected, 2);
    assert(history.push(call).drop_last() =~= history);
}

broadcast use vstd::seq_lib::group_seq_properties;

pub(super) trait Reader {
    type Scope;
    spec fn scope(&self) -> Self::Scope;
    // Maximum cumulative byte count, including any earlier history.
    spec fn ceiling(scope:Self::Scope)->int;
    type Error: IoDiagnostic;
    spec fn fd(&self)->i32;
    spec fn reads(&self) -> Seq<Transfer<Self::Error>>;
    spec fn interruptions_left(&self) -> nat;
    spec fn retryable(error: Self::Error) -> bool;
    fn interrupted(error: &Self::Error) -> (r: bool) ensures r == Self::retryable(*error);

    fn read(&mut self, buf: &mut [u8], max: usize) -> (r: Result<usize, Self::Error>)
        requires max <= old(buf).len(),
        ensures
            final(self).scope() == old(self).scope(), final(self).fd()==old(self).fd(),
            final(buf).len() == old(buf).len(),
            final(self).reads() == old(self).reads().push(Transfer {
                fd:old(self).fd(), available:max, count:requested(max),
                reply: match r { Ok(n) => Ok(final(buf)@.take(n as int)), Err(e) => Err(e) },
            }),
            r matches Ok(n) ==> n <= requested(max),
            r matches Err(e) ==> e.raw_errno() is Some,
            r matches Err(e) && Self::retryable(e) ==>
                final(self).interruptions_left() < old(self).interruptions_left();

    fn read_buf(&mut self, buf: &mut Cursor) -> (r: Result<(), Self::Error>)
        requires old(buf).valid(),
        ensures
            final(self).scope() == old(self).scope(), final(self).fd()==old(self).fd(),
            final(buf).valid(),
            old(buf).used <= final(buf).used <= old(buf).used + requested(old(buf).available),
            final(buf).available + final(buf).used == old(buf).available + old(buf).used,
            final(buf).bytes@.take(old(buf).used as int) == old(buf).bytes@,
            final(self).reads() == old(self).reads().push(Transfer {
                fd:old(self).fd(), available:old(buf).available, count:requested(old(buf).available),
                reply: match r {Ok(())=>Ok(final(buf).bytes@.skip(old(buf).used as int)),Err(e)=>Err(e)},
            }),
            r is Err ==> final(buf).used==old(buf).used,
            r matches Err(e) ==> e.raw_errno() is Some,
            r matches Err(e) && Self::retryable(e) ==>
                final(self).interruptions_left() < old(self).interruptions_left();
}

pub(super) open spec fn terminal_read_error<R:Reader>(prior: nat, source: &R) -> Option<R::Error> {
    if source.reads().len() <= prior { None }
    else {
        match source.reads().last().reply {
            Err(e) if !R::retryable(e) => Some(e),
            _ => None,
        }
    }
}

pub(super) open spec fn reached_eof<R:Reader>(prior: nat, source: &R) -> bool {
    let reads = source.reads();
    &&& reads.len() > prior
    &&& reads.last().count > 0
    &&& reads.last().reply is Ok
    &&& reads.last().bytes().len() == 0
}

// A collector can follow a successful nonempty transfer or retry an
// interruption. The first positive-count EOF or hard error ends the read.
#[verifier::opaque]
pub(super) open spec fn receipts<R:Reader>(initial:Seq<Transfer<R::Error>>,source:&R)->bool {
    let log=source.reads();
    &&& initial.is_prefix_of(log)
    &&& forall|i:int| initial.len()<=i<log.len() ==> {
        let row=#[trigger] log[i];
        &&& row.fits(source,log.take(i))
        &&& i+1<log.len() ==> match row.reply {
            Ok(bytes)=>bytes.len()>0,
            Err(e)=>R::retryable(e),
        }
    }
}

pub(super) open spec fn pending<R:Reader>(initial:Seq<Transfer<R::Error>>,source:&R)->bool {
    &&& initial.len()<=source.reads().len()
    &&& receipts(initial,source)
    &&& terminal_read_error(initial.len(),source) is None
    &&& !reached_eof(initial.len(),source)
}

proof fn advance<R:Reader>(initial:Seq<Transfer<R::Error>>,start:&R,end:&R)
    requires pending(initial,start), start.fd()==end.fd(), start.scope()==end.scope(),
        start.reads()!=end.reads() ==> {
            let row=end.reads().last();
            &&& end.reads()==start.reads().push(row)
            &&& row.fits(start,start.reads())
        },
    ensures receipts(initial,end), initial.len()<=end.reads().len(),
{
    reveal(receipts);
    let a=start.reads();
    let b=end.reads();
    if a!=b {
        assert(b.take(initial.len() as int) =~= initial);
        assert forall|i:int| initial.len()<=i<b.len() implies ({
            let row=#[trigger] b[i];
            &&& row.fits(end,b.take(i))
            &&& i+1<b.len() ==> match row.reply {
                Ok(bytes)=>bytes.len()>0,
                Err(e)=>R::retryable(e),
            }
        }) by {
            if i<a.len() {
                assert(b[i]==a[i]);
                assert(b.take(i) =~= a.take(i));
                if i+1==a.len() {assert(a[i]==a.last());}
            } else { assert(b[i]==b.last()); assert(b.take(i) =~= a); }
        }
    }
}

struct Take {
    limit: u64,
}

impl Take {
    spec fn transferred<R:Reader>(before: &Self, after: &Self, start: &R, end: &R, capacity: usize,
        bytes: Seq<u8>, r: Result<(), R::Error>) -> bool {
        &&& if before.limit == 0 {
            end.reads() == start.reads() && bytes.len() == 0 && r == Ok(())
        } else {
            let available=if before.limit<capacity { before.limit as usize } else { capacity };
            bytes.len()<=requested(available) && end.reads() == start.reads().push(Transfer {
                fd:start.fd(),available,count:requested(available),
                reply:match r {Ok(())=>Ok(bytes),Err(e)=>Err(e)},
            })
        }
        &&& end.scope() == start.scope() && end.fd()==start.fd()
        &&& (r matches Err(e) && R::retryable(e) ==> end.interruptions_left() < start.interruptions_left())
        &&& r matches Err(e) ==> bytes.len()==0 && e.raw_errno() is Some
        &&& after.limit + bytes.len() == before.limit
        &&& collected(end.reads()) == collected(start.reads()) + bytes
    }

    fn read<R:Reader>(&mut self, inner: &mut R, buf: &mut [u8]) -> (r: Result<usize, R::Error>)
        ensures final(buf).len() == old(buf).len(), r matches Ok(n) ==> n <= old(buf).len(),
            Self::transferred(old(self), final(self), old(inner), final(inner), old(buf).len(),
                match r { Ok(n) => final(buf)@.take(n as int), Err(_) => Seq::empty() },
                match r { Ok(_) => Ok(()), Err(e) => Err(e) }),
    {
        broadcast use collected_push;
        include!(concat!(env!("RUST_RESPONSE_STREAM"), "/take_read.rs"))
    }

    fn read_buf<R:Reader>(&mut self, inner: &mut R, buf: &mut Cursor) -> (r: Result<(), R::Error>)
        requires old(buf).valid(),
        ensures
            final(buf).valid(), old(buf).used <= final(buf).used,
            final(buf).available + final(buf).used == old(buf).available + old(buf).used,
            final(buf).bytes@.take(old(buf).used as int) == old(buf).bytes@,
            Self::transferred(old(self), final(self), old(inner), final(inner), old(buf).available,
                final(buf).bytes@.skip(old(buf).used as int), r),
    {
        broadcast use collected_push;
        include!(concat!(env!("RUST_RESPONSE_STREAM"), "/take_read_buf.rs"))
    }
}

// The public observation of the implicit TryReserveError conversion.
pub(super) open spec fn reservation<T,E:IoDiagnostic>(r:Result<T,E>)->bool {
    r matches Err(e) && e==E::simple(Category::OutOfMemory)
        && e.category() is OutOfMemory && e.raw_errno() is None
        && e.has_ref()==Some(false) && e.message() is None
        && e.payload() is None && e.read_payload() is None
}

fn reserve_error<E:IoDiagnostic,F>(_:F) -> (e:E)
    ensures reservation(Result::<(),E>::Err(e)),
{
    let kind=include!(concat!(env!("RUST_RESPONSE_STREAM"),"/reserve_kind.rs"));
    let ghost code=E::discriminant(kind);
    assert(simple_round_trip(code)) by (bit_vector);
    include!(concat!(env!("RUST_RESPONSE_STREAM"),"/new_simple.rs"))
}

pub(super) trait Buffer {
    type Refusal;
    spec fn reservation_failed(&self) -> bool;
    fn fresh() -> (r: Self) where Self:Sized ensures r.bytes() == Seq::<u8>::empty(), r.room() == 0, !r.reservation_failed();
    fn into_vec(self) -> (out: Vec<u8>) where Self:Sized ensures out@ == self.bytes();

    spec fn bytes(&self) -> Seq<u8>;
    spec fn room(&self) -> usize;

    fn len(&self) -> (n: usize) ensures n == self.bytes().len();
    fn capacity(&self) -> (n: usize) ensures n == self.room();

    fn try_reserve(&mut self, additional: usize) -> (r: Result<(), Self::Refusal>)
        requires valid_contents(old(self).bytes().len(), old(self).room()),
        ensures valid_contents(final(self).bytes().len(), final(self).room()), final(self).bytes() == old(self).bytes(),
            final(self).room() >= old(self).room(),
            final(self).reservation_failed()==(r is Err),
            r is Ok ==> final(self).room() >= final(self).bytes().len() + additional;

    fn extend(&mut self, probe: &[u8], count: usize)
        requires valid_contents(old(self).bytes().len(), old(self).room()), count <= probe.len(),
        ensures valid_contents(final(self).bytes().len(), final(self).room()), final(self).bytes() == old(self).bytes() + probe@.take(count as int),
            final(self).reservation_failed()==old(self).reservation_failed(), final(self).room() >= old(self).room();

    fn set_len(&mut self, len: usize, cursor: &Cursor)
        requires valid_contents(old(self).bytes().len(), old(self).room()), cursor.valid(),
            len == old(self).bytes().len() + cursor.used, len <= old(self).room(),
        ensures valid_contents(final(self).bytes().len(), final(self).room()), final(self).room() == old(self).room(),
            final(self).reservation_failed()==old(self).reservation_failed(), final(self).bytes() == old(self).bytes() + cursor.bytes@;
}

pub(super) open spec fn valid_contents(n: nat, cap: usize) -> bool { n <= cap <= isize::MAX }

spec fn valid<B:Buffer>(buf: &B) -> bool { valid_contents(buf.bytes().len(), buf.room()) }

spec fn initialized<B:Buffer>(buf: &B, at: usize) -> bool {
    at <= buf.room()
}

spec fn accounts<R:Reader,B:Buffer>(reader: &Take, source: &R, buf: &B,
    prior: Seq<u8>, limit: u64) -> bool {
    let stored = buf.bytes();
    &&& limit == reader.limit + stored.len()
    &&& collected(source.reads()) == prior + stored
}

const PROBE_SIZE: usize = include!(concat!(env!("RUST_RESPONSE_STREAM"), "/probe_size.rs"));
const DEFAULT_BUF_SIZE: usize = include!(concat!(env!("RUST_RESPONSE_STREAM"), "/default_buffer_size.rs"));

#[verifier::loop_isolation(false)]
fn small_probe_read<R:Reader,B:Buffer>(r: &mut Take, source: &mut R, buf: &mut B,
    Ghost(history): Ghost<Seq<Transfer<R::Error>>>, Ghost(limit): Ghost<u64>) -> (result: Result<usize, R::Error>)
    requires valid(old(buf)), !old(buf).reservation_failed(), pending(history,old(source)),
        accounts(old(r),old(source),old(buf),collected(history),limit),
        collected(old(source).reads()).len()+old(r).limit<=R::ceiling(old(source).scope()),
    ensures valid(final(buf)), final(buf).room() >= old(buf).room(),
        receipts(history,final(source)), final(source).fd()==old(source).fd(), !final(buf).reservation_failed(),
        result matches Ok(n) && n>0 ==> pending(history,final(source)),
        result == Ok(0usize) && final(r).limit > 0 ==> reached_eof(history.len(),final(source)),
        terminal_read_error(history.len(),final(source))==result.err(),
        final(source).scope() == old(source).scope(),
        accounts(final(r),final(source),final(buf),collected(history),limit),
        match result {
            Ok(n) => final(buf).bytes().len() == old(buf).bytes().len() + n,
            Err(_) => final(buf).bytes() == old(buf).bytes(),
        },
{
    assert((i64::MAX as usize) > 0usize) by (bit_vector);
    let ghost old_contents = buf.bytes();
    let ghost old_room = buf.room();
    let ghost scope = source.scope();
    let ghost old_limit = r.limit;
    let ghost before_reads = collected(source.reads());
    include!(concat!(env!("RUST_RESPONSE_STREAM"), "/small_probe.rs"))
}

// Only an interrupted read may continue at the same cursor. The pinned
// Linux file reader never reports an error with newly committed bytes.
#[verifier::loop_isolation(false)]
fn retry<R:Reader>(r:&mut Take,source:&mut R,cursor:&mut Cursor,
    Ghost(history):Ghost<Seq<Transfer<R::Error>>>) -> (result:Result<(),R::Error>)
    requires pending(history,old(source)),old(cursor).valid(),old(cursor).used==0,old(cursor).available>0,
        collected(old(source).reads()).len()+old(r).limit<=R::ceiling(old(source).scope()),
    ensures final(source).scope()==old(source).scope(), final(source).fd()==old(source).fd(),
        receipts(history,final(source)), terminal_read_error(history.len(),final(source))==result.err(),
        final(cursor).valid(), final(cursor).used<=old(cursor).available,
        final(cursor).used>0 ==> pending(history,final(source)),
        result is Ok && final(cursor).used==0 && final(r).limit>0 ==> reached_eof(history.len(),final(source)),
        final(r).limit+final(cursor).used==old(r).limit,
        collected(final(source).reads())==collected(old(source).reads())+final(cursor).bytes@,
{
    assert((i64::MAX as usize) > 0usize) by (bit_vector);
    include!(concat!(env!("RUST_RESPONSE_STREAM"), "/retry.rs"))
}

#[verifier::loop_isolation(false)]
fn default_read_to_end<R: Reader, B: Buffer>(r: &mut Take, source: &mut R, buf: &mut B)
    -> (result: Result<usize, R::Error>)
    requires valid(old(buf)), !old(buf).reservation_failed(), old(buf).bytes().len()==0,
        collected(old(source).reads()).len()+old(r).limit<=R::ceiling(old(source).scope()),
    ensures valid(final(buf)), final(source).scope() == old(source).scope(),
        result is Ok && final(r).limit > 0 ==> reached_eof(old(source).reads().len(),final(source)),
        receipts(old(source).reads(),final(source)), final(source).fd()==old(source).fd(),
        if final(buf).reservation_failed() {
            reservation(result) && pending(old(source).reads(),final(source))
        } else { terminal_read_error(old(source).reads().len(),final(source))==result.err() },
        accounts(final(r), final(source), final(buf), collected(old(source).reads()),
            old(r).limit),
        result matches Ok(n) ==> final(buf).bytes().len() == old(buf).bytes().len() + n,
{
    assert((i64::MAX as usize) > 0usize) by (bit_vector);
    let ghost history = source.reads();
    assert(pending(history,source)) by {reveal(receipts);}
    let ghost scope = source.scope();
    let ghost prior = collected(source.reads());
    let ghost original_limit = r.limit;
    include!(concat!(env!("RUST_RESPONSE_STREAM"), "/default_read_to_end.rs"))
}


pub(super) fn read_to_end_capped<R:Reader,B:Buffer>(source: &mut R, limit: u64, buf: &mut B)
    -> (r: Result<usize, R::Error>)
    requires old(buf).bytes().len() == 0, old(buf).room() == 0, !old(buf).reservation_failed(),
        collected(old(source).reads()).len()+limit<=R::ceiling(old(source).scope()),
    ensures final(source).scope() == old(source).scope(),
        final(buf).bytes().len() <= limit,
        r is Ok && final(buf).bytes().len() < limit ==> reached_eof(old(source).reads().len(),final(source)),
        receipts(old(source).reads(),final(source)), final(source).fd()==old(source).fd(),
        if final(buf).reservation_failed() {
            reservation(r) && pending(old(source).reads(),final(source))
        } else { terminal_read_error(old(source).reads().len(),final(source))==r.err() },
        collected(final(source).reads()) == collected(old(source).reads()) + final(buf).bytes(),
        r matches Ok(n) ==> final(buf).bytes().len() == n,
{
    let mut take = include!(concat!(env!("RUST_RESPONSE_STREAM"), "/take.rs"));
    assert(take.limit == limit);
    include!(concat!(env!("RUST_RESPONSE_STREAM"), "/read_to_end.rs"))
}

}
