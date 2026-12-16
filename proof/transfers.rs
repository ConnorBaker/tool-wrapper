//! The cursor denoted by a finite prefix of positioned transfers.

use vstd::prelude::*;

verus! {

pub(crate) const READ_LIMIT: usize = i64::MAX as usize;
pub(crate) mod libc { pub(crate) const EINTR: i32 = 4; }

pub(crate) struct Raw<B> {
    pub(crate) fd: i32, pub(crate) offset: i64, pub(crate) count: usize, pub(crate) buf: B,
    pub(crate) raw: i64, pub(crate) errno: i32,
}

pub(crate) open spec fn unsigned(offset: i64) -> u64 { #[verifier::truncate] (offset as u64) }

impl<B> Raw<B> {
    pub(crate) open spec fn interrupted(self) -> bool { self.raw == -1 && self.errno == libc::EINTR }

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

/// The acknowledged byte position after the native attempts for one request.
pub(crate) open spec fn cursor<B,E>(start: int, prior: nat, trace: Seq<Raw<B>>,
    request: spec_fn(Raw<B>,int) -> Option<usize>, os_error: spec_fn(i32) -> E,
    zero: E, result: Result<(),E>,
) -> Option<int>
    decreases trace.len(),
{
    if trace.len() <= prior { if result is Ok { Some(start) } else { None } }
    else {
        let call = trace.last();
        match cursor(start,prior,trace.drop_last(),request,os_error,zero,Ok(())) {
            Some(at) if unsigned(call.offset) == at => match request(call,at) {
                Some(count) => match (call.raw,result) {
                    (n, Ok(())) if 0 < n <= count => Some(at + n),
                    (-1, Ok(())) if call.interrupted() => Some(at),
                    (0, Err(e)) if e == zero => Some(at),
                    (-1, Err(e)) if !call.interrupted() && e == os_error(call.errno) => Some(at),
                    _ => None,
                },
                None => None,
            },
            _ => None,
        }
    }
}

}
