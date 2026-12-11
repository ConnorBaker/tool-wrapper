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
