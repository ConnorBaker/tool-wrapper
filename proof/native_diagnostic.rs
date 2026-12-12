//! Refine stderr diagnostics to the pinned formatter and Linux write receipt.

use crate::diagnostic_exit::WriteResult;
use crate::native_commit::{self, Observations, current_slots};
use crate::native_directory::descriptors;
use crate::native_invocation::{self, Errno, Image, Linux as Invocation, ProcessView, Running};
use crate::native_wait::Error as IoError;
use crate::public_exec::FormatError;
use native_invocation::libc::{SIG_DFL, SIG_IGN, SIGPIPE};
use std::cmp;
use vstd::prelude::*;

include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/constants.rs"));
const READ_LIMIT: usize = include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/limit.rs"));

verus! {

#[derive(Clone, Copy)]
pub(super) enum Error { Os(i32), NoProgress }

#[verifier::inline]
spec fn errno_value(error: Error) -> Option<i32> {
    match error { Error::Os(errno) => Some(errno), Error::NoProgress => None }
}

fn raw_errno(error: Error) -> (r: Option<i32>)
    ensures r == errno_value(error),
{ match error { Error::Os(errno) => Some(errno), Error::NoProgress => None } }

pub(super) struct Call {
    pub(super) fd: i32,
    pub(super) description: Option<int>,
    // At the kernel pipe step, the write found no readers and generated SIGPIPE.
    pub(super) broken_pipe: bool,
    pub(super) offered: Seq<u8>,
    pub(super) count: usize,
    pub(super) raw: i64,
    pub(super) errno: i32,
}

pub(super) closed spec fn accepted(call: Call) -> Seq<u8> {
    if call.raw < 0 { Seq::empty() } else { call.offered.take(call.raw as int) }
}

pub(super) open spec fn description(image: Image, fd: i32) -> Option<int> {
    if fd >= 0 && image.0.contains_key(fd as u32) { Some(image.0[fd as u32].description) } else { None }
}

pub(super) open spec fn returning_ready<K: Invocation>(io: &K) -> bool {
    io.installed() is None && !(io.errno_state() is Pending)
}

pub(super) open spec fn ready<K: Invocation>(io: &K) -> bool {
    returning_ready(io) && io.image().1 == SIG_IGN
}

pub(super) open spec fn terminates_on_pipe<K: Invocation>(io: &K) -> bool {
    io.image().1 == SIG_DFL && !io.frame().0.2.contains(SIGPIPE)
}

pub(super) open spec fn same_image<K: Invocation>(before: &K, after: &K) -> bool {
    before.image() == after.image() && before.frame().0 == after.frame().0
        && before.installed() == after.installed() && before.pipe_calls() == after.pipe_calls()
        && crate::native_invocation::same_activity(before,after)
}

pub(super) trait Linux: Invocation<Auxiliary=Seq<Call>> + Sized {
    fn write(&mut self, fd: i32, buf: &[u8], count: usize) -> (raw: i64)
        requires returning_ready(old(self)), count <= buf.len(), count <= i64::MAX,
        ensures same_image(old(self),final(self)),
            final(self).frame().1 == old(self).frame().1.push(final(self).frame().1.last()),
            ({
                let call = final(self).frame().1.last();
                &&& sink(call,old(self).image(),fd)
                &&& call.broken_pipe ==> !terminates_on_pipe(old(self))
                &&& call.offered == buf@ && call.count == count && call.raw == raw
                &&& raw == -1 || 0 <= raw <= count
                &&& final(self).errno_state() == if raw == -1 { Errno::Pending(call.errno) } else { Errno::Clear }
                &&& final(self).interrupts() <= old(self).interrupts()
                &&& (raw == -1 && call.errno == EINTR ==> final(self).interrupts() < old(self).interrupts())
            });
}

pub(super) trait Actor: Observations + Running + Sized {
    type Stderr: Linux + FormatError<IoError>;
    type Context;
    spec fn stderr(&self) -> Self::Stderr;
    spec fn stderr_context(&self) -> Self::Context;

    // The lock writes in this process using the table at this native cut.
    fn stderr_mut(&mut self) -> (r:&mut Self::Stderr)
        ensures *r == old(self).stderr(), *final(r) == final(self).stderr(),
            r.image().0 == descriptors(current_slots(old(self))),
            r.frame().0.0 == old(self).pid(), returning_ready(r),
            final(self).pid() == old(self).pid(), final(self).stderr_context() == old(self).stderr_context(),
            native_commit::unchanged_history(old(self),final(self));
}

pub(super) open spec fn actor_frame<K:Actor>(before:&K,after:&K) -> bool {
    &&& after.pid() == before.pid()
    &&& after.stderr_context() == before.stderr_context()
    &&& native_commit::unchanged_history(before,after)
}

pub(super) open spec fn actor_message<K:Actor>(before:&K,after:&K,text:Seq<u8>,reply:WriteResult) -> bool {
    let start = before.stderr();
    let end = after.stderr();
    &&& start.image().0 == descriptors(current_slots(before))
    &&& start.frame().0.0 == before.pid()
    &&& stderr_returned(&start,&end)
    &&& printed(&start,&end,text,reply)
}

spec fn stream(trace: Seq<Call>, restore: bool) -> Seq<u8>
    decreases trace.len(),
{
    if trace.len() == 0 { Seq::empty() } else {
        let c = trace.last();
        stream(trace.drop_last(),restore) + if restore && c.raw == -1 && c.errno == EBADF {
            c.offered
        } else { accepted(c) }
    }
}

#[verifier::inline]
spec fn delivered(trace: Seq<Call>) -> Seq<u8> { stream(trace,false) }

spec fn restored<K: Linux>(io:&K) -> Seq<u8> { stream(io.frame().1,true) }

// Reinsert only the unconsumed fragment tails at their actual EBADF cuts.
spec fn accounted<K: Linux>(a:&K,b:&K,text:Seq<u8>,complete:bool) -> bool {
    let n = restored(b).len() - restored(a).len();
    &&& 0 <= n <= text.len()
    &&& restored(b) == restored(a) + text.take(n)
    &&& complete ==> n == text.len()
}

spec fn reply(call: Call) -> Result<usize, Error> {
    if call.raw == -1 { Err(Error::Os(call.errno)) } else { Ok(call.raw as usize) }
}

fn cvt<K: Linux>(io: &mut K, t: i64) -> (r: Result<i64, Error>)
    requires old(io).frame().1.len() > 0, old(io).frame().1.last().raw == t,
        old(io).errno_state() == if t == -1 { Errno::Pending(old(io).frame().1.last().errno) } else { Errno::Clear },
    ensures r == if t == -1 { Err(Error::Os(old(io).frame().1.last().errno)) } else { Ok(t) },
        final(io).frame() == old(io).frame(), same_image(old(io),final(io)), !(final(io).errno_state() is Pending),
        final(io).interrupts() == old(io).interrupts(),
{ include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/cvt.rs")) }

pub(super) closed spec fn sink(call: Call, image: Image, fd: i32) -> bool {
    &&& call.fd == fd
    &&& call.description == description(image,fd)
    &&& call.description is None ==> call.raw == -1 && call.errno == EBADF
    &&& call.broken_pipe ==> call.description is Some && (0 < call.raw || call.raw == -1 && call.errno == EPIPE)
}

#[verifier::inline]
spec fn observed<K: Linux>(before: &K, after: &K, fd: i32, bytes: Seq<u8>, r: Result<usize, Error>) -> bool {
    let call = after.frame().1.last();
    &&& same_image(before,after) && returning_ready(after)
    &&& after.frame().1 == before.frame().1.push(call)
    &&& sink(call,before.image(),fd)
    &&& call.broken_pipe ==> !terminates_on_pipe(before)
    &&& call.offered == bytes
    &&& (call.raw == -1 || 0 <= call.raw <= call.count)
    &&& call.count == if bytes.len() <= READ_LIMIT { bytes.len() } else { READ_LIMIT as nat }
    &&& r == reply(call)
    &&& delivered(after.frame().1) == delivered(before.frame().1) + accepted(call)
    &&& after.interrupts() <= before.interrupts()
    &&& (r == Err(Error::Os(EINTR)) ==> after.interrupts() < before.interrupts())
    &&& (r matches Ok(n) ==> n <= bytes.len())
}

fn descriptor_write<K: Linux>(io: &mut K, fd: i32, buf: &[u8]) -> (r: Result<usize, Error>)
    requires returning_ready(old(io)),
    ensures observed(old(io),final(io),fd,buf@,r),
{
    let ghost before = *io;
    include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/descriptor_write.rs"))
}

fn stderr<K: Linux>(io: &mut K, buf: &[u8]) -> (r: Result<usize, Error>)
    requires returning_ready(old(io)),
    ensures observed(old(io),final(io),2,buf@,r),
{ include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/stderr.rs")) }

fn tail(buf: &[u8], n: usize) -> (r: &[u8])
    requires n <= buf.len(),
    ensures r@ == buf@.skip(n as int),
{ &buf[n..] }

#[verifier::inline]
spec fn prefix<K: Linux>(before: &K, after: &K, want: Seq<u8>, n: int) -> bool {
    0 <= n <= want.len() && delivered(after.frame().1) == delivered(before.frame().1) + want.take(n)
}

#[verifier::inline]
spec fn written<K: Linux>(before: &K, after: &K) -> int {
    delivered(after.frame().1).len() - delivered(before.frame().1).len()
}

pub(super) open spec fn stderr_effect<K: Linux>(before: &K, after: &K) -> bool {
    let start = before.frame().1;
    let end = after.frame().1;
    &&& before.image().0 == after.image().0 && before.frame().0 == after.frame().0
    &&& before.installed() == after.installed() && returning_ready(after)
    &&& crate::native_invocation::same_activity(before,after)
    &&& start.is_prefix_of(end)
    &&& forall|i:int| start.len() <= i < end.len() ==> sink(#[trigger] end[i],before.image(),2)
}

pub(super) open spec fn stderr_after<K: Linux>(before: &K, after: &K) -> bool {
    stderr_effect(before,after) && ready(after)
}

pub(super) open spec fn stderr_returned<K: Linux>(before: &K, after: &K) -> bool {
    let start = before.frame().1;
    let end = after.frame().1;
    &&& stderr_effect(before,after) && before.image().1 == after.image().1
    &&& before.pipe_calls() == after.pipe_calls()
    &&& terminates_on_pipe(before) ==> forall|i:int| start.len() <= i < end.len() ==> !(#[trigger] end[i]).broken_pipe
}

proof fn followed<K: Linux>(before: &K, middle: &K, after: &K)
    requires stderr_returned(before,middle), stderr_returned(middle,after),
    ensures stderr_returned(before,after),
{
    let mid = middle.frame().1;
    let all = after.frame().1;
    assert forall|i:int| before.frame().1.len() <= i < all.len()
        implies sink(#[trigger] all[i],before.image(),2)
            && (terminates_on_pipe(before) ==> !all[i].broken_pipe) by {
        if i < mid.len() { assert(all[i] == mid[i]); }
    }
}

#[verifier::loop_isolation(false)]
fn write_all<K: Linux>(io: &mut K, data: &[u8]) -> (r: Result<(), Error>)
    requires returning_ready(old(io)),
    ensures stderr_returned(old(io),final(io)), prefix(old(io),final(io),data@,written(old(io),final(io))),
        accounted(old(io),final(io),data@,r is Ok || r == Err(Error::Os(EBADF))),
        (r is Ok) <==> written(old(io),final(io)) == data@.len(),
        r is Err ==> final(io).frame().1.len() > old(io).frame().1.len() &&
            match r {
                Err(Error::NoProgress) => final(io).frame().1.last().raw == 0,
                Err(Error::Os(e)) => final(io).frame().1.last().raw == -1 && final(io).frame().1.last().errno == e && e != EINTR,
                _ => false,
            },
{
    let mut buf = data;
    let ghost start = *io;
    assert(stderr_returned(&start,&start));
    while !buf.is_empty()
        invariant buf.len() <= data.len(), buf@ == data@.skip((data.len()-buf.len()) as int),
            restored(io) == restored(&start) + data@.take((data.len()-buf.len()) as int),
            prefix(&start,io,data@,(data.len()-buf.len()) as int),
            stderr_returned(&start,io),
        decreases buf.len(), io.interrupts(),
    {
        let ghost before = buf@;
        let ghost before_write = *io;
        let ghost at = (data.len()-buf.len()) as int;
        let outcome = stderr(io, buf);
        proof {
            assert(io.frame().1.drop_last() =~= before_write.frame().1);
            assert(stderr_returned(&before_write,io));
            followed(&start,&before_write,io);
            let used = if let Ok(n) = outcome { n as int } else { 0 };
            assert(delivered(io.frame().1) =~= delivered(before_write.frame().1) + before.take(used));
            assert(data@.take(at) + before.take(used) =~= data@.take(at + used));
            assert(delivered(io.frame().1) =~= delivered(start.frame().1) + data@.take(at + used));
            if outcome == Err(Error::Os(EBADF)) {
                assert(restored(io) =~= restored(&start) + data@);
                assert(data@.take(data.len() as int) =~= data@);
                assert(accounted(&start,io,data@,true));
            } else {
                assert(restored(io) =~= restored(&start) + data@.take(at + used));
            }
        }
        include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/advance.rs"));
        proof {
            let consumed = before.len() - buf.len();
            assert(data@.take(at) + before.take(consumed) =~= data@.take(at + consumed));
            assert(before.skip(consumed) =~= data@.skip(at + consumed));
        }
    }
    Ok(())
}

fn is_ebadf(err: Error) -> (r: bool)
    ensures r == (err == Error::Os(EBADF)),
{ include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/ebadf.rs")) }

// Account for failures only in the writes made by this diagnostic.
spec fn write_evidence(trace:Seq<Call>, start:nat, outcome:WriteResult) -> bool {
    let last = trace.last();
    &&& outcome.1@ ==> exists|i:int| start <= i < trace.len()
        && (#[trigger] trace[i]).raw == -1 && trace[i].errno == EBADF
    &&& match outcome.0 {
        Ok(()) => true,
        Err(Error::NoProgress) => start < trace.len() && last.raw == 0,
        Err(Error::Os(e)) => start < trace.len() && last.raw == -1 && last.errno == e
            && e != EBADF && e != EINTR,
    }
}

fn fragment<K: Linux>(io: &mut K, data: &[u8]) -> (r: (Result<(), Error>, Ghost<bool>))
    requires returning_ready(old(io)),
    ensures stderr_returned(old(io),final(io)), r.1@ ==> r.0 is Ok,
        write_evidence(final(io).frame().1,old(io).frame().1.len(),r),
        prefix(old(io),final(io),data@,written(old(io),final(io))),
        accounted(old(io),final(io),data@,r.0 is Ok),
        (r.0 is Ok && !r.1@) <==> written(old(io),final(io)) == data@.len(),
{
    let r = write_all(io, data);
    let ghost hidden = r == Err(Error::Os(EBADF));
    let shown = include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/handle_ebadf.rs"));
    proof {
        if hidden {
            let log = io.frame().1;
            assert(log[log.len()-1].errno == EBADF);
        }
    }
    (shown, Ghost(hidden))
}

#[derive(Clone, Copy)]
pub(super) enum Diagnostic { Os(i32), InvalidName }

fn invalid_name() -> (r: Diagnostic) ensures r is InvalidName { Diagnostic::InvalidName }

fn startup_error(error: Option<Diagnostic>) -> (r: Diagnostic)
    ensures r == match error { Some(e) => e, None => Diagnostic::InvalidName },
{ include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/startup_error.rs")) }

pub(super) struct Spelling {
    pub(super) lossy: spec_fn(Seq<u8>) -> Seq<u8>,
    pub(super) decimal: spec_fn(i32) -> Seq<u8>,
    pub(super) strerror: spec_fn(i32) -> Seq<u8>,
}

pub(super) struct Text<'a> {
    pub(super) after_name: &'a [u8],
    pub(super) after_program: &'a [u8],
    pub(super) before_number: &'a [u8],
    pub(super) after_number: &'a [u8],
    pub(super) invalid_name: &'a [u8],
}

pub(super) closed spec fn format_text(spell: Spelling, name: Seq<u8>, program: Option<Seq<u8>>,
    error: Diagnostic, text: Text) -> Seq<u8>
{
    (spell.lossy)(name) + text.after_name@ +
    (match program { Some(p) => (spell.lossy)(p) + text.after_program@, None => Seq::empty() }) +
    (match error {
        Diagnostic::Os(e) => (spell.strerror)(e) + text.before_number@ + (spell.decimal)(e) + text.after_number@,
        Diagnostic::InvalidName => text.invalid_name@,
    }) + (b"\n")@
}

// The pinned formatter sends its ordered string fragments to write_all and
// stops on the first error that escapes StderrRaw. Its actual decomposition
// of each Display value is deliberately unconstrained.
pub(super) closed spec fn joined(parts: Seq<Vec<u8>>) -> Seq<u8>
    decreases parts.len()
{
    if parts.len() == 0 { Seq::empty() } else { parts[0]@ + joined(parts.skip(1)) }
}

pub(super) proof fn joined_concat(left:Seq<Vec<u8>>, right:Seq<Vec<u8>>)
    ensures joined(left+right) == joined(left)+joined(right),
    decreases left.len(),
{
    if left.len() == 0 {
        assert(left+right =~= right);
    } else {
        assert((left+right)[0] == left[0]);
        assert((left+right).skip(1) =~= left.skip(1)+right);
        joined_concat(left.skip(1),right);
        assert((left[0]@+joined(left.skip(1)))+joined(right)
            =~= left[0]@+(joined(left.skip(1))+joined(right)));
    }
}

pub(super) proof fn joined_empty()
    ensures joined(Seq::empty()) == Seq::<u8>::empty(),
{}

pub(super) proof fn joined_one(piece:Vec<u8>)
    ensures joined(seq![piece]) == piece@,
{
    let parts = seq![piece];
    assert(parts.len() == 1 && parts[0] == piece);
    assert(parts.skip(1) =~= Seq::<Vec<u8>>::empty());
    joined_empty();
    assert(joined(parts) == piece@+Seq::<u8>::empty());
    assert(piece@+Seq::<u8>::empty() =~= piece@);
}

pub(super) trait ErrorLine<E>: Linux {
    spec fn display(error:E) -> Seq<u8>;
    spec fn lossy_label(label:Seq<u8>) -> Seq<u8>;

    fn line_fragments(&self, label:Option<&[u8]>, prefix:&[u8], error:&E) -> (parts:Vec<Vec<u8>>)
        ensures joined(parts@) == (match label { Some(name) => Self::lossy_label(name@), None => Seq::empty() })
            + prefix@ + Self::display(*error) + b"\n"@;
}

pub(super) trait Formatter {
    spec fn spelling() -> Spelling;

    fn fragments(&self, name: &[u8], program: Option<&[u8]>, error: Diagnostic, text: Text)
        -> (r: Vec<Vec<u8>>)
        ensures joined(r@) == format_text(Self::spelling(),name@, match program { Some(p) => Some(p@), None => None },error,text);
}

fn formatted<K: Linux>(io: &mut K, parts: &[Vec<u8>], at: usize)
    -> (r: (Result<(), Error>, Ghost<bool>))
    requires returning_ready(old(io)), at <= parts.len(),
    ensures stderr_returned(old(io),final(io)),
        accounted(old(io),final(io),joined(parts@.skip(at as int)),r.0 is Ok),
        write_evidence(final(io).frame().1,old(io).frame().1.len(),r), !r.1@ ==> {
        let text = joined(parts@.skip(at as int));
        &&& prefix(old(io),final(io),text,written(old(io),final(io)))
        &&& r.0 is Ok ==> written(old(io),final(io)) == text.len()
    },
    decreases parts.len() - at,
{
    if at == parts.len() {
        assert(stderr_returned(io,io));
        return (Ok(()),Ghost(false));
    }
    let ghost prior = *io;
    let ghost remaining = parts@.skip(at as int);
    let ghost suffix = parts@.skip(at as int + 1);
    let piece = &parts[at];
    proof {
        assert(remaining[0] == *piece);
        assert(remaining.skip(1) =~= suffix);
        assert(joined(remaining) == piece@ + joined(suffix));
    }
    let (result, lost) = fragment(io, piece.as_slice());
    let ghost mid = *io;
    if result.is_err() {
        proof {
            let m = restored(io).len() - restored(&prior).len();
            assert(joined(remaining).take(m) =~= piece@.take(m));
            let n = written(&prior,io);
            assert(n <= piece.len());
            assert(joined(remaining).take(n) =~= piece@.take(n));
        }
        return (result,lost);
    }
    let (rest, next_lost) = formatted(io,parts,at+1);
    let ghost lost_any = lost@ || next_lost@;
    proof {
        followed(&prior,&mid,io);
        let m = restored(io).len() - restored(&mid).len();
        assert(restored(&mid) == restored(&prior) + piece@);
        assert(joined(remaining).take(piece.len() + m) =~= piece@ + joined(suffix).take(m));
        assert(restored(io) =~= restored(&prior) + joined(remaining).take(piece.len() + m));
        if lost@ {
            let log = mid.frame().1;
            let i = choose|i:int| prior.frame().1.len() <= i < log.len()
                && (#[trigger] log[i]).raw == -1 && log[i].errno == EBADF;
            assert(io.frame().1[i] == log[i]);
        }
        if !lost_any {
            let n = written(&mid,io);
            assert(delivered(mid.frame().1) == delivered(prior.frame().1) + piece@);
            assert(joined(remaining).take(piece.len() + n) =~= piece@ + joined(suffix).take(n));
            assert(delivered(io.frame().1) =~= delivered(prior.frame().1) + joined(remaining).take(piece.len() + n));
            assert(written(&prior,io) == piece.len() + n);
        }
    }
    (rest,Ghost(lost_any))
}

pub(super) fn write_fragments<K: Linux>(io: &mut K, parts: &[Vec<u8>])
    -> (r: (Result<(), Error>, Ghost<bool>))
    requires returning_ready(old(io)),
    ensures stderr_returned(old(io),final(io)), printed(old(io),final(io),joined(parts@),r),
{
    assert(parts@.skip(0) =~= parts@);
    formatted(io,parts,0)
}

pub(super) closed spec fn message(spell: Spelling, name: Seq<u8>, program: Option<Seq<u8>>, errno: Option<i32>) -> Seq<u8> {
    (spell.lossy)(name) + (match program {
        Some(p) => (b" wrapper: error: exec ")@ + (spell.lossy)(p) + (b": ")@,
        None => (b" wrapper: error: ")@,
    }) + (match errno {
        Some(e) => (spell.strerror)(e) + (b" (os error ")@ + (spell.decimal)(e) + (b")")@,
        None => (b"invalid installed wrapper name")@,
    }) + (b"\n")@
}

pub(super) closed spec fn printed<K: Linux>(before: &K, after: &K, text: Seq<u8>,
    outcome: (Result<(), Error>, Ghost<bool>)) -> bool
{
    &&& accounted(before,after,text,outcome.0 is Ok)
    &&& write_evidence(after.frame().1,before.frame().1.len(),outcome)
    &&& !outcome.1@ ==> {
        &&& prefix(before,after,text,written(before,after))
        &&& outcome.0 is Ok ==> written(before,after) == text.len()
    }
}

fn report<K: Linux + Formatter>(io: &mut K, name: &[u8], program: Option<&[u8]>, error: Diagnostic)
    -> (r: (Result<(), Error>, Ghost<bool>))
    requires ready(old(io)),
    ensures stderr_after(old(io),final(io)), final(io).pipe_calls() == old(io).pipe_calls(),
        printed(old(io),final(io),message(K::spelling(),name@,
        match program { Some(p) => Some(p@), None => None },
        match error { Diagnostic::Os(e) => Some(e), Diagnostic::InvalidName => None }),r),
{
    let (after_name, after_program): (&[u8], &[u8]) = match program {
        Some(_) => include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/exec_text.rs")),
        None => (include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/startup_text.rs")),b""),
    };
    let (before_number, after_number): (&[u8], &[u8]) = include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/os_text.rs"));
    let invalid_name: &[u8] = include!(concat!(env!("NATIVE_DIAGNOSTIC"), "/invalid_name.rs"));
    let parts = io.fragments(name,program,error,Text { after_name, after_program, before_number, after_number, invalid_name });
    proof {
        let program_bytes = match program { Some(p) => Some(p@), None => None };
        let errno = match error { Diagnostic::Os(e) => Some(e), Diagnostic::InvalidName => None };
        assert(joined(parts@) =~= message(K::spelling(),name@,program_bytes,errno));
    }
    write_fragments(io,parts.as_slice())
}

pub(super) fn report_startup<K: Linux + Formatter>(io: &mut K, name: &[u8], error: Option<i32>)
    -> (r: (Result<(), Error>, Ghost<bool>))
    requires ready(old(io)),
    ensures stderr_after(old(io),final(io)), final(io).pipe_calls() == old(io).pipe_calls(),
        printed(old(io),final(io),message(K::spelling(),name@,None,error),r),
{
    let observed = match error { Some(e) => Some(Diagnostic::Os(e)), None => None };
    report(io,name,None,startup_error(observed))
}

pub(super) fn report_exec<K: Linux + Formatter>(io: &mut K, name: &[u8], program: &[u8], errno: i32)
    -> (r: (Result<(), Error>, Ghost<bool>))
    requires ready(old(io)),
    ensures stderr_after(old(io),final(io)), final(io).pipe_calls() == old(io).pipe_calls(),
        printed(old(io),final(io),message(K::spelling(),name@,Some(program@),Some(errno)),r),
{ report(io,name,Some(program),Diagnostic::Os(errno)) }

pub(super) proof fn through_guard<K: Linux>(before: &K, guarded: &K, after: &K,
    text: Seq<u8>, outcome: (Result<(),Error>,Ghost<bool>))
    requires before.frame() == guarded.frame(), before.image().0 == guarded.image().0,
        crate::native_invocation::same_activity(before,guarded),
        before.installed() == guarded.installed(), stderr_after(guarded,after), printed(guarded,after,text,outcome),
    ensures stderr_after(before,after), printed(before,after,text,outcome),
{}

} // verus!
