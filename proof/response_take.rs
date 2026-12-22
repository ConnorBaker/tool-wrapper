//! A capped read is a prefix of positive-count reads on one descriptor.

use crate::std_wait::io_errno;
use crate::transfers::libc::EINTR;
use std::io;
use vstd::prelude::*;

verus! {

#[verus::trusted]
pub struct Transfer {
    pub fd: i32,
    pub count: usize,
    pub reply: Result<Seq<u8>,io::Error>,
}

impl Transfer {
    #[verus::trusted(spec)]
    pub open spec fn bytes(self)->Seq<u8> {
        match self.reply { Ok(bytes)=>bytes,Err(_)=>Seq::empty() }
    }
}

#[verus::trusted(spec)]
pub closed spec fn collected(history: Seq<Transfer>) -> Seq<u8>
    decreases history.len(),
{
    if history.len() == 0 { Seq::empty() }
    else { collected(history.drop_last()) + history.last().bytes() }
}

// These transfers follow a successful rewind to the beginning.
pub open spec fn stable(calls:Seq<Transfer>,image:Seq<u8>) -> bool {
    forall|i:int| 0<=i<calls.len() ==> {
        let row=#[trigger] calls[i];
        let at=collected(calls.take(i)).len() as int;
        row.reply matches Ok(bytes) ==> {
            &&& at+bytes.len()<=image.len() && bytes==image.subrange(at,at+bytes.len())
            &&& row.count>0 && bytes.len()==0 ==> at==image.len()
        }
    }
}

pub proof fn prefix(calls:Seq<Transfer>,image:Seq<u8>,end:int)
    requires stable(calls,image),0<=end<=calls.len(),
    ensures ({
        let data=collected(calls.take(end));
        &&& data.is_prefix_of(image)
        &&& 0<end && calls[end-1].count>0 && calls[end-1].reply==Ok(Seq::empty())
            ==> data==image
    }),
    decreases end,
{
    if end>0 {
        let prev=calls.take(end-1);
        let row=calls[end-1];
        prefix(calls,image,end-1);
        let at=collected(prev).len() as int;
        assert(calls.take(end) =~= prev.push(row));
        collected_push(prev,row);
        assert(image.take(at)+row.bytes() =~= image.take(at+row.bytes().len()));
        assert(collected(calls.take(end)) =~= image.take(at+row.bytes().len()));
    }
}

broadcast proof fn collected_push(history: Seq<Transfer>, call: Transfer)
    ensures #[trigger] collected(history.push(call)) == collected(history) + call.bytes(),
{
    reveal_with_fuel(collected, 2);
    assert(history.push(call).drop_last() =~= history);
}

broadcast use vstd::seq_lib::group_seq_properties;


#[verus::trusted(spec)]
pub open spec fn terminal_read_error(
    calls: Seq<Transfer>,
) -> Option<io::Error> {
    if calls.len() == 0 { None }
    else {
        match calls.last().reply {
            Err(e) if io_errno(&e)!=Some(EINTR) => Some(e),
            _ => None,
        }
    }
}

#[verus::trusted(spec)]
pub open spec fn reached_eof(calls: Seq<Transfer>) -> bool {
    calls.len()>0 && calls.last().count>0 && calls.last().reply==Ok(Seq::empty())
}

// Every attempted syscall respects the remaining cap. Only a successful
// positive read or EINTR can have a successor.
#[verifier::opaque]
#[verus::trusted(spec)]
pub open spec fn receipts(
    calls: Seq<Transfer>, fd: i32, limit: int,
) -> bool {
    &&& forall|i:int| 0<=i<calls.len() ==> {
        let row=#[trigger] calls[i];
        &&& row.fd==fd && row.count>0 && row.bytes().len()<=row.count
        &&& collected(calls.take(i)).len()+row.count<=limit
        &&& row.reply matches Err(e) ==> io_errno(&e) is Some
        &&& i+1<calls.len() ==> match row.reply {
            Ok(bytes)=>bytes.len()>0,
            Err(e)=>io_errno(&e)==Some(EINTR),
        }
    }
}

// The pinned standard library distinguishes a vector reservation failure
// from a kernel ENOMEM. These are public observations of std::io::Error.
#[verus::trusted]
pub uninterp spec fn reservation(e:io::Error)->bool;

// Read::take and Read::read_to_end supply this contract on a Linux File.
// Failure can advance the file over a prefix that the caller never receives.
#[verus::trusted(spec)]
pub open spec fn collection(
    calls: Seq<Transfer>, fd: i32, limit: int,
    result: Result<Seq<u8>,io::Error>,
) -> bool {
    let bytes=collected(calls);
    &&& receipts(calls,fd,limit)
    &&& bytes.len()<=limit
    &&& match result {
        Ok(data) => terminal_read_error(calls) is None
            && bytes==data && data.len()<=limit
            && (data.len()<limit ==> reached_eof(calls)),
        Err(e) if io_errno(&e) is None => reservation(e)
            && terminal_read_error(calls) is None && !reached_eof(calls),
        Err(e) => terminal_read_error(calls)==Some(e),
    }
}

}
