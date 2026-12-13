//! The cursor denoted by a finite prefix of positioned transfers.

use vstd::prelude::*;

verus! {

pub(crate) const READ_LIMIT: usize = include!(concat!(env!("RUST_UNIX_FILE_EXT"), "/read_limit.rs"));
pub(crate) mod libc { pub(crate) const EINTR: i32 = 4; }

pub(crate) struct Call<B,E> {
    pub(crate) at: u64, pub(crate) buf: B, pub(crate) reply: Result<usize,E>,
}

pub(crate) struct Raw<B> {
    pub(crate) fd: i32, pub(crate) offset: i64, pub(crate) count: usize, pub(crate) buf: B,
    pub(crate) raw: i64, pub(crate) errno: i32,
}

pub(crate) open spec fn unsigned(offset: i64) -> u64 { #[verifier::truncate] (offset as u64) }

impl<B> Raw<B> {
    pub(crate) open spec fn interrupted(self) -> bool { self.raw == -1 && self.errno == libc::EINTR }

    pub(crate) open spec fn receipt<E,D>(self, buf: D, os: spec_fn(i32) -> E) -> Call<D,E> {
        Call { at: unsigned(self.offset), buf,
            reply: if self.raw == -1 { Err(os(self.errno)) } else { Ok(self.raw as usize) } }
    }
}

// Only constrain replies to this request. The implementation must establish
// which calls are necessary, including whether any are needed at all.
pub(crate) open spec fn advancing<B>(prior:nat, trace:Seq<Raw<B>>) -> bool {
    forall|i:int| prior <= i < trace.len() ==> (#[trigger] trace[i]).interrupted() || trace[i].raw > 0
}

// A transfer extends the physical history as well as the projected cursor.
// Each appended native attempt uses this slot and samples errno exactly on -1.
pub(crate) trait History: Sized {
    spec fn follows(&self, earlier:&Self) -> bool;
    proof fn initial(&self) ensures self.follows(self);
}

pub(crate) open spec fn admitted<B>(c:Raw<B>, fd:int, offered:spec_fn(B)->nat) -> bool {
    &&& c.fd == fd
    &&& c.count == if offered(c.buf) < READ_LIMIT { offered(c.buf) } else { READ_LIMIT as nat }
    &&& c.raw == -1 || (0 <= c.raw <= c.count && (c.raw > 0 ==> c.offset >= 0))
}

pub(crate) open spec fn recorded<B>(start:(Seq<Raw<B>>,nat), end:(Seq<Raw<B>>,nat), fd:int, offered:spec_fn(B)->nat) -> bool {
    let n = start.0.len();
    &&& start.0.is_prefix_of(end.0)
    &&& end.1 == start.1 + end.0.skip(n as int).filter(|c:Raw<B>| c.raw == -1).len()
    &&& forall|i:int| n <= i < end.0.len() ==> admitted(#[trigger] end.0[i],fd,offered)
}

pub(crate) proof fn unchanged<B>(state:(Seq<Raw<B>>,nat), fd:int, offered:spec_fn(B)->nat)
    ensures recorded(state,state,fd,offered),
{
    assert(state.0.skip(state.0.len() as int) =~= Seq::empty());
}

pub(crate) proof fn append<B>(
    start:(Seq<Raw<B>>,nat), before:(Seq<Raw<B>>,nat), end:(Seq<Raw<B>>,nat), fd:int, offered:spec_fn(B)->nat,
)
    requires recorded(start,before,fd,offered), end.0 == before.0.push(end.0.last()),
        admitted(end.0.last(),fd,offered),
        end.1 == before.1 + if end.0.last().raw == -1 { 1int } else { 0int },
    ensures recorded(start,end,fd,offered),
{
    let suffix = before.0.skip(start.0.len() as int);
    let c = end.0.last();
    assert(end.0.skip(start.0.len() as int) =~= suffix.push(c));
    suffix.lemma_filter_push(c, |x:Raw<B>| x.raw == -1);
}

pub(crate) fn narrow(n: i64) -> (out: usize)
    requires 0 <= n <= usize::MAX, ensures out == n,
{ n as usize }

/// A valid request supplies the still-unfinished suffix and witnesses its attempted length.
pub(crate) open spec fn cursor<B,E>(start: int, prior: nat, trace: Seq<Call<B,E>>,
    request: spec_fn(B,int) -> Option<usize>, interrupted: E, zero: E, result: Result<(),E>,
) -> Option<int>
    decreases trace.len(),
{
    if trace.len() <= prior { if result is Ok { Some(start) } else { None } }
    else {
        let call = trace.last();
        match cursor(start,prior,trace.drop_last(),request,interrupted,zero,Ok(())) {
            Some(at) if call.at == at => match request(call.buf,at) {
                Some(count) => match (call.reply,result) {
                    (Ok(n), Ok(())) if 0 < n <= count => Some(at + n),
                    (Err(e), Ok(())) if e == interrupted => Some(at),
                    (Ok(0), Err(e)) if e == zero => Some(at),
                    (Err(e), Err(error)) if e != interrupted && e == error => Some(at),
                    _ => None,
                },
                None => None,
            },
            _ => None,
        }
    }
}

}
