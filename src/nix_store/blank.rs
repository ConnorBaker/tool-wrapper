//! Greedy, fixed-width replacement on the original bytes.

use super::{lexical::first_non_digit, scan::HASH_LEN};

#[cfg(verus_keep_ghost)]
use super::scan::{candidate_at, digit};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) open spec fn matches_at(bytes: Seq<u8>, index: int, hash: Option<&[u8; HASH_LEN]>) -> bool {
        match hash {
            Some(h) => 0 <= index && index + HASH_LEN <= bytes.len()
                && bytes.subrange(index,index + HASH_LEN) == h@,
            None => candidate_at(bytes,index),
        }
    }

    // Independent greedy specification. At a match emit exactly 32 'e'
    // bytes and advance past it. Otherwise retain one original byte.
    pub(super) open spec fn render(b: Seq<u8>, i: int, h: Option<&[u8; HASH_LEN]>) -> (Seq<u8>, bool)
        decreases b.len() - i,
    {
        if i < 0 || i + HASH_LEN > b.len() {
            (b.skip(i), false)
        } else if matches_at(b, i, h) {
            (Seq::new(HASH_LEN as nat, |_: int| b'e') + render(b, i + HASH_LEN, h).0, true)
        } else {
            (seq![b[i]] + render(b, i+1, h).0, render(b, i+1, h).1)
        }
    }

    proof fn skipped(b: Seq<u8>, i: int, end: int, h: Option<&[u8; HASH_LEN]>)
        requires 0 <= i <= end <= b.len(),
            forall|j: int| i <= j < end ==> !#[trigger] matches_at(b,j,h),
        ensures render(b,i,h).0 == b.subrange(i,end) + render(b,end,h).0,
            render(b,i,h).1 == render(b,end,h).1,
        decreases end-i,
    {
        if i == end || i + HASH_LEN > b.len() {
            assert(b.subrange(i,end) + b.skip(end) =~= b.skip(i));
            assert(b.subrange(i,i) =~= Seq::empty());
        } else {
            skipped(b,i+1,end,h);
            assert(seq![b[i]] + b.subrange(i+1,end) =~= b.subrange(i,end));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(changed =>
    ensures (final(bytes)@, changed) == render(old(bytes)@, 0, hash),
        final(bytes)@.len() == old(bytes)@.len(),
))]
pub(super) fn blank(bytes: &mut [u8], hash: Option<&[u8; HASH_LEN]>) -> bool {
    let mut at = 0;
    let mut changed = false;
    proof_decl! { let ghost original = old(bytes)@; }
    proof! { assert(bytes@.take(0) =~= Seq::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant at <= bytes.len(), bytes.len() == original.len(),
            forall|j: int| at <= j < bytes.len() ==> bytes@[j] == original[j],
            bytes@.take(at as int) + render(original, at as int, hash).0 == render(original,0,hash).0,
            (changed || render(original,at as int,hash).1) == render(original,0,hash).1,
        decreases bytes.len() - at,
    ))]
    while bytes.len() - at >= HASH_LEN {
        let window = &bytes[at..at + HASH_LEN];
        proof! { assert(window@ =~= original.subrange(at as int, at + HASH_LEN)); }
        // A non-digit rules out every start through its position. An exact
        // hash mismatch rules out only the current start.
        let mismatch = match hash {
            Some(h) if !window.starts_with(h) => Some(0),
            Some(_) => None,
            None => first_non_digit(window),
        };
        proof_decl! { let ghost prefix = bytes@.take(at as int); }
        if let Some(k) = mismatch {
            proof! {
                assert forall|j:int| at <= j <= at+k implies !#[trigger] matches_at(original,j,hash) by {
                    if hash is None && matches_at(original,j,hash) {
                        assert(digit(original.subrange(j,j+HASH_LEN)[at+k-j]));
                    }
                }
                skipped(original,at as int,at+k+1,hash);
                assert(bytes@.take(at+k+1) =~= prefix + original.subrange(at as int,at+k+1));
            }
            at += k + 1;
        } else {
            proof! { if let Some(h) = hash { assert(window@ =~= h@); } }
            bytes[at..at + HASH_LEN].copy_from_slice(&[b'e'; HASH_LEN]);
            proof! {
                assert(bytes@.take(at+HASH_LEN) =~= prefix + Seq::new(HASH_LEN as nat, |_: int| b'e'));
            }
            changed = true;
            at += HASH_LEN;
        }
    }
    proof! { assert(bytes@ =~= bytes@.take(at as int) + original.skip(at as int)); }
    changed
}
