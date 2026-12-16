//! Contract for returning diagnostic writes through Rust std on Linux.

use crate::diagnostic_exit::WriteResult;
use crate::native_commit::{self, Observations, current_slots};
use crate::native_directory::descriptors;
use crate::native_invocation::libc::{EBADF, EINTR, EPIPE, SIG_DFL, SIG_IGN, SIGPIPE};
use crate::native_invocation::{Image, Linux as Invocation, ProcessView, Running};
use crate::native_wait::Error as IoError;
use crate::public_exec::FormatError;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy)]
pub(super) enum Error { Os(i32), NoProgress }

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

pub(super) trait Linux: Invocation<Auxiliary=Seq<Call>> + Sized {
    // External contract for Rust std's returning stderr formatter. A write
    // interrupted before progress can be retried. EBADF may be absorbed by
    // std's stderr adapter and accounts only for the unconsumed fragment.
    // The trace identifies every write's actual sink and accepted prefix.
    fn write_fragments(&mut self, parts: &[Vec<u8>]) -> (r: WriteResult)
        requires returning_ready(old(self)),
        ensures stderr_returned(old(self),final(self)),
            printed(old(self),final(self),joined(parts@),r);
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

spec fn restored<K: Invocation<Auxiliary=Seq<Call>>>(io:&K) -> Seq<u8> { stream(io.frame().1,true) }

// Reinsert only the unconsumed fragment tails at their actual EBADF cuts.
spec fn accounted<K: Invocation<Auxiliary=Seq<Call>>>(a:&K,b:&K,text:Seq<u8>,complete:bool) -> bool {
    let n = restored(b).len() - restored(a).len();
    &&& 0 <= n <= text.len()
    &&& restored(b) == restored(a) + text.take(n)
    &&& complete ==> n == text.len()
}

pub(super) closed spec fn sink(call: Call, image: Image, fd: i32) -> bool {
    &&& call.fd == fd
    &&& call.count <= call.offered.len() && call.count <= i64::MAX
    &&& call.raw == -1 || 0 <= call.raw <= call.count
    &&& call.description == description(image,fd)
    &&& call.description is None ==> call.raw == -1 && call.errno == EBADF
    &&& call.broken_pipe ==> call.description is Some && (0 < call.raw || call.raw == -1 && call.errno == EPIPE)
}

#[verifier::inline]
spec fn prefix<K: Invocation<Auxiliary=Seq<Call>>>(before: &K, after: &K, want: Seq<u8>, n: int) -> bool {
    0 <= n <= want.len() && delivered(after.frame().1) == delivered(before.frame().1) + want.take(n)
}

#[verifier::inline]
spec fn written<K: Invocation<Auxiliary=Seq<Call>>>(before: &K, after: &K) -> int {
    delivered(after.frame().1).len() - delivered(before.frame().1).len()
}

pub(super) open spec fn stderr_effect<K: Invocation<Auxiliary=Seq<Call>>>(before: &K, after: &K) -> bool {
    let start = before.frame().1;
    let end = after.frame().1;
    &&& before.image().0 == after.image().0 && before.frame().0 == after.frame().0
    &&& before.installed() == after.installed() && returning_ready(after)
    &&& crate::native_invocation::same_activity(before,after)
    &&& start.is_prefix_of(end)
    &&& forall|i:int| start.len() <= i < end.len() ==> sink(#[trigger] end[i],before.image(),2)
}

pub(super) open spec fn stderr_after<K: Invocation<Auxiliary=Seq<Call>>>(before: &K, after: &K) -> bool {
    stderr_effect(before,after) && ready(after)
}

pub(super) open spec fn stderr_returned<K: Invocation<Auxiliary=Seq<Call>>>(before: &K, after: &K) -> bool {
    let start = before.frame().1;
    let end = after.frame().1;
    &&& stderr_effect(before,after) && before.image().1 == after.image().1
    &&& before.pipe_calls() == after.pipe_calls()
    &&& terminates_on_pipe(before) ==> forall|i:int| start.len() <= i < end.len() ==> !(#[trigger] end[i]).broken_pipe
}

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

pub(super) struct Spelling {
    pub(super) lossy: spec_fn(Seq<u8>) -> Seq<u8>,
    pub(super) decimal: spec_fn(i32) -> Seq<u8>,
    pub(super) strerror: spec_fn(i32) -> Seq<u8>,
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

    fn diagnostic_fragments(&self, name: &[u8], program: Option<&[u8]>, errno: Option<i32>)
        -> (r: Vec<Vec<u8>>)
        ensures joined(r@) == message(Self::spelling(),name@,
            match program { Some(p) => Some(p@), None => None },errno);
}

pub(super) fn write_fragments<K: Linux>(io: &mut K, parts: &[Vec<u8>]) -> (r: WriteResult)
    requires returning_ready(old(io)),
    ensures stderr_returned(old(io),final(io)), printed(old(io),final(io),joined(parts@),r),
{
    io.write_fragments(parts)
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

pub(super) closed spec fn printed<K: Invocation<Auxiliary=Seq<Call>>>(before: &K, after: &K, text: Seq<u8>,
    outcome: (Result<(), Error>, Ghost<bool>)) -> bool
{
    &&& accounted(before,after,text,outcome.0 is Ok)
    &&& write_evidence(after.frame().1,before.frame().1.len(),outcome)
    &&& !outcome.1@ ==> {
        &&& prefix(before,after,text,written(before,after))
        &&& outcome.0 is Ok ==> written(before,after) == text.len()
    }
}

fn report<K: Linux + Formatter>(io: &mut K, name: &[u8], program: Option<&[u8]>, errno: Option<i32>)
    -> (r: (Result<(), Error>, Ghost<bool>))
    requires ready(old(io)),
    ensures stderr_after(old(io),final(io)), final(io).pipe_calls() == old(io).pipe_calls(),
        printed(old(io),final(io),message(K::spelling(),name@,
        match program { Some(p) => Some(p@), None => None },
        errno),r),
{
    let parts = io.diagnostic_fragments(name,program,errno);
    write_fragments(io,parts.as_slice())
}

pub(super) fn report_startup<K: Linux + Formatter>(io: &mut K, name: &[u8], error: Option<i32>)
    -> (r: (Result<(), Error>, Ghost<bool>))
    requires ready(old(io)),
    ensures stderr_after(old(io),final(io)), final(io).pipe_calls() == old(io).pipe_calls(),
        printed(old(io),final(io),message(K::spelling(),name@,None,error),r),
{
    report(io,name,None,error)
}

pub(super) fn report_exec<K: Linux + Formatter>(io: &mut K, name: &[u8], program: &[u8], errno: i32)
    -> (r: (Result<(), Error>, Ghost<bool>))
    requires ready(old(io)),
    ensures stderr_after(old(io),final(io)), final(io).pipe_calls() == old(io).pipe_calls(),
        printed(old(io),final(io),message(K::spelling(),name@,Some(program@),Some(errno)),r),
{ report(io,name,Some(program),Some(errno)) }

pub(super) proof fn through_guard<K: Linux>(before: &K, guarded: &K, after: &K,
    text: Seq<u8>, outcome: (Result<(),Error>,Ghost<bool>))
    requires before.frame() == guarded.frame(), before.image().0 == guarded.image().0,
        crate::native_invocation::same_activity(before,guarded),
        before.installed() == guarded.installed(), stderr_after(guarded,after), printed(guarded,after,text,outcome),
    ensures stderr_after(before,after), printed(before,after,text,outcome),
{}

} // verus!
