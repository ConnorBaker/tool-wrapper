//! A positioned read may run only for the first vacant cell and only with
//! the requested interval. Give the reader a false precondition on a hit or
//! exhaustion; for a miss make it return an arbitrary, possibly failing reply.

#[cfg(verus_keep_ghost)]
use super::{Slot, read, skipped, skips};
#[cfg(verus_keep_ghost)]
use crate::file_bytes::located;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    spec fn needs_read<C: Slot>(slots: Seq<C>, at: u64, count: u64) -> bool {
        exists|i:int| 0 <= i < slots.len() && skipped(slots, i, at, count)
            && (#[trigger] slots[i]).contents() is None
    }

    proof fn first<C:Slot>(slots:Seq<C>, n:nat, at:u64, count:u64) -> (i:nat)
        requires n <= slots.len(),
        ensures i <= n, skipped(slots,i as int,at,count), i < n ==> !skips(slots[i as int],at,count),
        decreases n,
    {
        if n == 0 { 0 } else {
            let i = first(slots,(n-1) as nat,at,count);
            if i+1 == n && skips(slots[i as int],at,count) { n } else { i }
        }
    }

    fn cache_reply<'a,C:Slot,E>(slots: &'a [C], at:u64, count:u64, reply:Result<Vec<u8>,E>, Ghost(image): Ghost<Seq<u8>>)
        -> (result:Result<&'a [u8],Option<E>>)
        requires
            forall|i:int| 0 <= i < slots.len() ==> ((#[trigger] slots@[i]).contents()
                matches Some((base,block)) ==> located(image,base as int,block@)),
            reply matches Ok(bytes) ==> bytes.len() == count && located(image,at as int,bytes@),
        ensures
            result matches Ok(part) ==> part.len() == count && located(image,at as int,part@),
            result matches Err(Some(error)) ==> needs_read(slots@,at,count) && reply == Err(error),
            (result == Err(None)) == skipped(slots@,slots.len() as int,at,count),
            needs_read(slots@,at,count) ==> match reply {
                Ok(bytes) => result matches Ok(part) && part@ == bytes@,
                Err(error) => result == Err(Some(error)),
            },
    {
        let ghost needed = needs_read(slots@,at,count);
        let result = read(slots,at,count,
            move |position:u64, length:u64| -> (r:Result<Vec<u8>,E>)
                requires needed, position == at, length == count,
                ensures r == reply,
            { reply });
        proof {
            let first = first(slots@,slots.len() as nat,at,count);
            if first < slots.len() {
                assert(skipped(slots@,first as usize as int,at,count));
                assert(!skipped(slots@,slots.len() as int,at,count));
            }
            if needed {
                let i = choose|i:int| 0 <= i < slots.len() && skipped(slots@,i,at,count)
                    && (#[trigger] slots@[i]).contents() is None;
                assert(skipped(slots@,i as usize as int,at,count));
            }
        }
        result
    }
}
