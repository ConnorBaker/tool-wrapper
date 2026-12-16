//! A capped read is a prefix of positive-count reads on one descriptor.

use crate::response_diagnostic::{Category, IoDiagnostic};
use crate::transfers::libc::EINTR;
use vstd::prelude::*;

verus! {

pub(super) struct Transfer<E> {
    pub(super) fd: i32,
    pub(super) count: usize,
    pub(super) reply: Result<Seq<u8>,E>,
}

impl<E> Transfer<E> {
    pub(super) open spec fn bytes(self)->Seq<u8> {
        match self.reply { Ok(bytes)=>bytes,Err(_)=>Seq::empty() }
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


pub(super) open spec fn terminal_read_error<E:IoDiagnostic>(
    prior: nat, calls: Seq<Transfer<E>>,
) -> Option<E> {
    if calls.len() <= prior { None }
    else {
        match calls.last().reply {
            Err(e) if e.raw_errno()!=Some(EINTR) => Some(e),
            _ => None,
        }
    }
}

pub(super) open spec fn reached_eof<E>(prior: nat, calls: Seq<Transfer<E>>) -> bool {
    calls.len()>prior && calls.last().count>0 && calls.last().reply==Ok(Seq::empty())
}

// Every attempted syscall respects the remaining cap. Only a successful
// positive read or EINTR can have a successor.
#[verifier::opaque]
pub(super) open spec fn receipts<E:IoDiagnostic>(
    prior: Seq<Transfer<E>>, calls: Seq<Transfer<E>>, fd: i32, limit: int,
) -> bool {
    &&& prior.is_prefix_of(calls)
    &&& forall|i:int| prior.len()<=i<calls.len() ==> {
        let row=#[trigger] calls[i];
        &&& row.fd==fd && row.count>0 && row.bytes().len()<=row.count
        &&& collected(calls.take(i)).len()+row.count<=collected(prior).len()+limit
        &&& row.reply matches Err(e) ==> e.raw_errno() is Some
        &&& i+1<calls.len() ==> match row.reply {
            Ok(bytes)=>bytes.len()>0,
            Err(e)=>e.raw_errno()==Some(EINTR),
        }
    }
}

// The pinned standard library distinguishes a vector reservation failure
// from a kernel ENOMEM. These are public observations of std::io::Error.
pub(super) open spec fn reservation<E:IoDiagnostic>(e:E)->bool {
    e.category() is OutOfMemory && e.raw_errno() is None
        && e.has_ref()==Some(false) && e.message() is None
        && e.payload() is None && e.read_payload() is None
}

// Read::take and Read::read_to_end supply this contract on a Linux File.
// Failure can advance the file over a prefix that the caller never receives.
pub(super) open spec fn collection<E:IoDiagnostic>(
    prior: Seq<Transfer<E>>, calls: Seq<Transfer<E>>, fd: i32, limit: int,
    result: Result<Seq<u8>,E>,
) -> bool {
    let bytes=collected(calls);
    &&& receipts(prior,calls,fd,limit)
    &&& collected(prior).is_prefix_of(bytes) && bytes.len()<=collected(prior).len()+limit
    &&& match result {
        Ok(data) => terminal_read_error(prior.len(),calls) is None
            && bytes==collected(prior)+data && data.len()<=limit
            && (data.len()<limit ==> reached_eof(prior.len(),calls)),
        Err(e) if e.raw_errno() is None => reservation(e)
            && terminal_read_error(prior.len(),calls) is None && !reached_eof(prior.len(),calls),
        Err(e) => terminal_read_error(prior.len(),calls)==Some(e),
    }
}

}
