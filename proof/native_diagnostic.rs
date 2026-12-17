//! Contract for returning diagnostic writes through Rust std on Linux.

use crate::diagnostic::Line;
use crate::diagnostic_exit::WriteResult;
use crate::native_commit::{self, Observations, current_slots};
use crate::native_directory::descriptors;
use crate::native_invocation::libc::{EBADF, EINTR, EPIPE, SIG_DFL, SIG_IGN, SIGPIPE};
use crate::native_invocation::{Image, Linux as Invocation, ProcessView, Running};
use crate::native_wait::Error as IoError;
use crate::quoted_path;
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

pub(super) trait PipeState {
    // Pending in the writing thread. The write contract excludes independent
    // generation and consumption of SIGPIPE during these fragments.
    spec fn pipe_pending(&self) -> bool;
}

pub(super) trait Linux: Invocation<Auxiliary=Seq<Call>> + PipeState + Sized {}

pub(super) trait Actor: Observations + Running + Sized {
    type Stderr: WriteLine<IoError>;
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

pub(super) open spec fn stderr_returned<K: Invocation<Auxiliary=Seq<Call>> + PipeState>(before: &K, after: &K) -> bool {
    let start = before.frame().1;
    let end = after.frame().1;
    let raised = exists|i:int| start.len() <= i < end.len() && (#[trigger] end[i]).broken_pipe;
    &&& stderr_effect(before,after) && before.image().1 == after.image().1
    &&& before.pipe_calls() == after.pipe_calls()
    &&& terminates_on_pipe(before) ==> !raised
    &&& after.pipe_pending() == (before.pipe_pending() || before.frame().0.2.contains(SIGPIPE) && raised)
}

pub(super) proof fn blocked_pipe_write<K: Linux>(before: &K, after: &K, i: int)
    requires stderr_returned(before,after), before.frame().0.2.contains(SIGPIPE),
        before.frame().1.len() <= i < after.frame().1.len(), after.frame().1[i].broken_pipe,
    ensures after.pipe_pending(),
{}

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

pub(super) trait FormatError<E>: quoted_path::Unicode + Sized {
    spec fn display(error:E) -> Seq<u8>;
    spec fn lossy(name:Seq<u8>) -> Seq<u8>;
}

pub(super) open spec fn line_text<K: FormatError<E>,E>(line:Line<Seq<u8>,E>) -> Seq<u8> {
    line.text(|name:Seq<u8>| K::lossy(name),|path:Seq<u8>| quoted_path::spelling::<K>(path),|error:E| K::display(error))
}

pub(super) trait WriteLine<E>: Linux + FormatError<E> {
    // The installed stderr adapter holds one lock around the line's format
    // operation. Its write fragments follow std's formatter and StderrRaw.
    fn write_line(&mut self, line: Line<&[u8],&E>) -> (reply: WriteResult)
        requires returning_ready(old(self)),
        ensures stderr_returned(old(self),final(self)),
            printed(old(self),final(self),line_text::<Self,E>(line.map(|n:&[u8]| n@,|e:&E| *e)),reply);
}

pub(super) trait Formatter: Linux {
    spec fn spelling() -> Spelling;

    fn write_errno(&mut self, line: Line<&[u8],Option<i32>>) -> (reply: WriteResult)
        requires ready(old(self)),
        ensures stderr_returned(old(self),final(self)),
            printed(old(self),final(self),errno_text(Self::spelling(),line.map(|n:&[u8]| n@,|e:Option<i32>| e)),reply);
}

pub(super) open spec fn errno_text(spell:Spelling, line:Line<Seq<u8>,Option<i32>>) -> Seq<u8> {
    line.text(spell.lossy,|_:Seq<u8>| Seq::empty(),|errno:Option<i32>| match errno {
        Some(e) => (spell.strerror)(e) + b" (os error "@ + (spell.decimal)(e) + b")"@,
        None => b"invalid installed wrapper name"@,
    })
}

pub(super) open spec fn message(spell:Spelling, name:Seq<u8>, program:Option<Seq<u8>>, errno:Option<i32>) -> Seq<u8> {
    errno_text(spell,match program { Some(p) => Line::Exec(name,p,errno), None => Line::Startup(name,errno) })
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

pub(super) proof fn through_guard<K: Linux>(before: &K, guarded: &K, after: &K,
    text: Seq<u8>, outcome: (Result<(),Error>,Ghost<bool>))
    requires before.frame() == guarded.frame(), before.image().0 == guarded.image().0,
        crate::native_invocation::same_activity(before,guarded),
        before.installed() == guarded.installed(), stderr_after(guarded,after), printed(guarded,after,text,outcome),
    ensures stderr_after(before,after), printed(before,after,text,outcome),
{}

} // verus!
