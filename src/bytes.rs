//! Shared byte searches and byte loans.

#[path = "bytes/borrowed.rs"]
pub(crate) mod borrowed;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    #[verus::trusted]
    pub open spec fn position(bytes:Seq<u8>, delimiter:u8) -> int {
        bytes.index_of_first(delimiter).unwrap_or(bytes.len() as int)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == position(bytes@,delimiter), r <= bytes.len(), r < bytes.len() ==> bytes@[r as int] == delimiter,
        forall|i:int| 0 <= i < r ==> (#[trigger] bytes@[i]) != delimiter,
))]
pub(crate) fn first(bytes: &[u8], delimiter: u8) -> usize {
    let found = bytes.iter().position({
        #[cfg_attr(verus_keep_ghost, verus_spec(r: bool => ensures r == (*byte == delimiter),))]
        |byte: &u8| *byte == delimiter
    });
    proof! {
        bytes@.index_of_first_ensures(delimiter);
        if let Some(i) = found {
            let k = position(bytes@,delimiter);
            if k < i { assert(bytes@[k] != delimiter); }
            if i < k { assert(bytes@[i as int] == delimiter); }
        }
    }
    found.unwrap_or(bytes.len())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (a@ == b@),))]
pub(crate) fn equal(a: &[u8], b: &[u8]) -> bool {
    let same = a.len() == b.len() && a.starts_with(b);
    proof! { if same { assert(a@ =~= b@); } }
    same
}
