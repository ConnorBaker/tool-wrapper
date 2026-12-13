//! The pinned archive reader's decimal loop and the two name delimiters.

use crate::{bytes, decimal};
use vstd::prelude::*;

verus! {
    pub(super) open(super) spec fn number(s:Seq<u8>) -> Option<u64> {
        let n = bytes::position(s,b' ');
        let prefix = s.take(n);
        if s.len() == 0 {Some(0)}
        else if n == 0 || !decimal::digits(prefix) || decimal::number(prefix) > u64::MAX {None}
        else {Some(decimal::number(prefix) as u64)}
    }
    pub(super) open(super) spec fn inline_end(field:Seq<u8>) -> int {
        let slash = bytes::position(field,47);
        if slash == field.len() {bytes::position(field,32)} else {slash}
    }

    spec fn prefix(s:Seq<u8>,i:int,value:u64) -> bool {
        &&& 0<=i<=bytes::position(s,32)<=s.len()
        &&& decimal::digits(s.take(i)) && decimal::number(s.take(i))==value
    }
}

#[verus_spec(x => requires radix==10,
    ensures x==if 48<=c as int<=57 {Some((c as int-48) as u32)} else {None},
)]
fn to_digit(c: char, radix: u32) -> Option<u32> {
    include!(concat!(env!("OBJECT_ARCHIVE_FIELDS"), "/to_digit.rs"))
}

#[verifier::loop_isolation(false)]
#[verus_spec(r => requires radix == 10, ensures r == number(digits@),)]
pub(super) fn parse_u64_digits(digits: &[u8], radix: u32) -> Option<u64> {
    proof! { digits@.index_of_first_ensures(32); }
    include!(concat!(env!("OBJECT_ARCHIVE_FIELDS"), "/digits.rs"))
}
