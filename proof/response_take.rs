//! Cap conservation in the pinned std Read implementations for Take.

use vstd::prelude::*;

verus! {

pub(super) struct Transfer<E> {
    pub(super) requested: usize,
    pub(super) bytes: Seq<u8>,
    pub(super) reply: Result<(), E>,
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
    else { collected(history.drop_last()) + history.last().bytes }
}

broadcast proof fn collected_push<E>(history: Seq<Transfer<E>>, call: Transfer<E>)
    ensures #[trigger] collected(history.push(call)) == collected(history) + call.bytes,
{
    reveal_with_fuel(collected, 2);
    assert(history.push(call).drop_last() =~= history);
}

broadcast use vstd::seq_lib::group_seq_properties;

pub(super) trait Reader {
    type Scope;
    spec fn scope(&self) -> Self::Scope;
    type Error;
    spec fn reads(&self) -> Seq<Transfer<Self::Error>>;
    spec fn interruptions_left(&self) -> nat;
    spec fn retryable(error: Self::Error) -> bool;
    fn interrupted(error: &Self::Error) -> (r: bool) ensures r == Self::retryable(*error);

    fn read(&mut self, buf: &mut [u8], max: usize) -> (r: Result<usize, Self::Error>)
        requires max <= old(buf).len(),
        ensures
            final(self).scope() == old(self).scope(),
            final(buf).len() == old(buf).len(),
            final(self).reads() == old(self).reads().push(Transfer {
                requested: requested(max),
                bytes: match r { Ok(n) => final(buf)@.take(n as int), Err(_) => Seq::empty() },
                reply: match r { Ok(_) => Ok(()), Err(e) => Err(e) },
            }),
            r matches Ok(n) ==> n <= max,
            r matches Err(e) && Self::retryable(e) ==>
                final(self).interruptions_left() < old(self).interruptions_left();

    fn read_buf(&mut self, buf: &mut Cursor) -> (r: Result<(), Self::Error>)
        requires old(buf).valid(),
        ensures
            final(self).scope() == old(self).scope(),
            final(buf).valid(),
            old(buf).used <= final(buf).used <= old(buf).used + old(buf).available,
            final(buf).available + final(buf).used == old(buf).available + old(buf).used,
            final(buf).bytes@.take(old(buf).used as int) == old(buf).bytes@,
            final(self).reads() == old(self).reads().push(Transfer {
                requested: requested(old(buf).available), reply: r,
                bytes: final(buf).bytes@.skip(old(buf).used as int),
            }),
            r matches Err(e) && Self::retryable(e) ==>
                final(self).interruptions_left() < old(self).interruptions_left();
}

pub(super) closed spec fn terminal_read_error<R:Reader>(prior: nat, source: &R) -> Option<R::Error> {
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
    &&& reads.last().requested > 0
    &&& reads.last().reply is Ok
    &&& reads.last().bytes.len() == 0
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
            end.reads() == start.reads().push(Transfer {
                requested: requested(if before.limit < capacity { before.limit as usize } else { capacity }),
                bytes, reply: r,
            })
        }
        &&& end.scope() == start.scope()
        &&& (r matches Err(e) && R::retryable(e) ==> end.interruptions_left() < start.interruptions_left())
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


pub(super) trait Buffer<E> {
    fn fresh() -> (r: Self) where Self:Sized ensures r.bytes() == Seq::<u8>::empty(), r.room() == 0;
    fn into_vec(self) -> (out: Vec<u8>) where Self:Sized ensures out@ == self.bytes();

    spec fn bytes(&self) -> Seq<u8>;
    spec fn room(&self) -> usize;

    fn len(&self) -> (n: usize) ensures n == self.bytes().len();
    fn capacity(&self) -> (n: usize) ensures n == self.room();

    fn try_reserve(&mut self, additional: usize) -> (r: Result<(), E>)
        requires valid_contents(old(self).bytes().len(), old(self).room()),
        ensures valid_contents(final(self).bytes().len(), final(self).room()), final(self).bytes() == old(self).bytes(),
            final(self).room() >= old(self).room(),
            r is Ok ==> final(self).room() >= final(self).bytes().len() + additional;

    fn extend(&mut self, probe: &[u8], count: usize)
        requires valid_contents(old(self).bytes().len(), old(self).room()), count <= probe.len(),
        ensures valid_contents(final(self).bytes().len(), final(self).room()), final(self).bytes() == old(self).bytes() + probe@.take(count as int),
            final(self).room() >= old(self).room();

    fn set_len(&mut self, len: usize, cursor: &Cursor)
        requires valid_contents(old(self).bytes().len(), old(self).room()), cursor.valid(),
            len == old(self).bytes().len() + cursor.used, len <= old(self).room(),
        ensures valid_contents(final(self).bytes().len(), final(self).room()), final(self).room() == old(self).room(),
            final(self).bytes() == old(self).bytes() + cursor.bytes@;
}

pub(super) open spec fn valid_contents(n: nat, cap: usize) -> bool { n <= cap <= isize::MAX }

spec fn valid<E,B:Buffer<E>>(buf: &B) -> bool { valid_contents(buf.bytes().len(), buf.room()) }

proof fn appended_after_prefix(prefix: Seq<u8>, middle: Seq<u8>, end: Seq<u8>)
    requires prefix.is_prefix_of(middle), middle.is_prefix_of(end),
    ensures prefix.is_prefix_of(end),
        end.skip(prefix.len() as int) == middle.skip(prefix.len() as int) + end.skip(middle.len() as int),
{
    assert(end.skip(prefix.len() as int) =~= middle.skip(prefix.len() as int) + end.skip(middle.len() as int));
}

spec fn initialized<E,B:Buffer<E>>(buf: &B, at: usize) -> bool {
    at <= buf.room()
}

spec fn accounts<R:Reader,B:Buffer<R::Error>>(reader: &Take, source: &R, buf: &B,
    initial: Seq<u8>, prior: Seq<u8>, limit: u64, pending: Seq<u8>) -> bool {
    let stored = buf.bytes().skip(initial.len() as int);
    &&& initial.is_prefix_of(buf.bytes())
    &&& limit == reader.limit + stored.len() + pending.len()
    &&& collected(source.reads()) == prior + stored + pending
}

const PROBE_SIZE: usize = include!(concat!(env!("RUST_RESPONSE_STREAM"), "/probe_size.rs"));
const DEFAULT_BUF_SIZE: usize = include!(concat!(env!("RUST_RESPONSE_STREAM"), "/default_buffer_size.rs"));

#[verifier::loop_isolation(false)]
fn small_probe_read<R:Reader,B:Buffer<R::Error>>(r: &mut Take, source: &mut R, buf: &mut B,
    Ghost(prior_calls): Ghost<nat>) -> (result: Result<usize, R::Error>)
    requires valid(old(buf)), terminal_read_error(prior_calls, old(source)) is None,
        prior_calls <= old(source).reads().len(),
    ensures valid(final(buf)), final(buf).room() >= old(buf).room(),
        prior_calls <= final(source).reads().len(),
        result == Ok(0usize) && final(r).limit > 0 ==> reached_eof(prior_calls,final(source)),
        terminal_read_error(prior_calls, final(source)) matches Some(e) ==> result == Err(e),
        final(source).scope() == old(source).scope(),
        accounts(final(r), final(source), final(buf), old(buf).bytes(), collected(old(source).reads()),
            old(r).limit, Seq::<u8>::empty()),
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

#[verifier::loop_isolation(false)]
fn default_read_to_end<R: Reader, B: Buffer<R::Error>>(r: &mut Take, source: &mut R, buf: &mut B)
    -> (result: Result<usize, R::Error>)
    requires valid(old(buf)),
    ensures valid(final(buf)), final(source).scope() == old(source).scope(),
        result is Ok && final(r).limit > 0 ==> reached_eof(old(source).reads().len(),final(source)),
        terminal_read_error(old(source).reads().len(), final(source)) matches Some(e) ==> result == Err(e),
        accounts(final(r), final(source), final(buf), old(buf).bytes(), collected(old(source).reads()),
            old(r).limit, Seq::<u8>::empty()),
        result matches Ok(n) ==> final(buf).bytes().len() == old(buf).bytes().len() + n,
{
    assert((i64::MAX as usize) > 0usize) by (bit_vector);
    let ghost initial = buf.bytes();
    let ghost prior_calls = source.reads().len();
    let ghost scope = source.scope();
    let ghost prior = collected(source.reads());
    let ghost original_limit = r.limit;
    include!(concat!(env!("RUST_RESPONSE_STREAM"), "/default_read_to_end.rs"))
}


pub(super) fn read_to_end_capped<R:Reader,B:Buffer<R::Error>>(source: &mut R, limit: u64, buf: &mut B)
    -> (r: Result<usize, R::Error>)
    requires old(buf).bytes().len() == 0, old(buf).room() == 0,
    ensures final(source).scope() == old(source).scope(),
        final(buf).bytes().len() <= limit,
        r is Ok && final(buf).bytes().len() < limit ==> reached_eof(old(source).reads().len(),final(source)),
        terminal_read_error(old(source).reads().len(), final(source)) matches Some(e) ==> r == Err(e),
        collected(final(source).reads()) == collected(old(source).reads()) + final(buf).bytes(),
        r matches Ok(n) ==> final(buf).bytes().len() == n,
{
    let mut take = include!(concat!(env!("RUST_RESPONSE_STREAM"), "/take.rs"));
    assert(take.limit == limit);
    include!(concat!(env!("RUST_RESPONSE_STREAM"), "/read_to_end.rs"))
}

}
