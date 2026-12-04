//! Finite-field reference functions checked against the locked reader by Kani.
//! Verus proves their byte semantics and uses them in the common-header decoder.

use crate::{bytes, decimal};
#[cfg(verus_keep_ghost)]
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
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => requires radix == 10, ensures r == number(s@),))]
pub(super) fn parse_u64_digits(s: &[u8], radix: u32) -> Option<u64> {
    debug_assert_eq!(radix, 10);
    if s.is_empty() {
        return Some(0);
    }
    let n = bytes::first(s, b' ');
    decimal::parse(&s[..n])
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == field@.take(inline_end(field@)),))]
pub(super) fn inline_name(field: &[u8]) -> &[u8] {
    let slash = bytes::first(field, b'/');
    let n = if slash == field.len() {
        bytes::first(field, b' ')
    } else {
        slash
    };
    &field[..n]
}
