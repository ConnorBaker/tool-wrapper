//! Unsigned ASCII decimal fields used in archive headers and procfs paths.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(crate) open spec fn digits(bytes: Seq<u8>) -> bool {
        bytes.all(|b| b'0' <= b <= b'9')
    }

    pub(crate) open spec fn number(bytes: Seq<u8>) -> int
        decreases bytes.len(),
    {
        if bytes.len() == 0 { 0 }
        else { number(bytes.drop_last()) * 10 + bytes.last() - b'0' }
    }

    proof fn prefix_value(bytes: Seq<u8>, n: int)
        requires digits(bytes), 0 <= n <= bytes.len(),
        ensures 0 <= number(bytes.take(n)) <= number(bytes),
        decreases bytes.len(),
    {
        if bytes.len() > 0 {
            let prev = bytes.drop_last();
            if n == bytes.len() {
                prefix_value(prev, n - 1);
                assert(bytes.take(n) =~= bytes);
            } else {
                prefix_value(prev, n);
                assert(prev.take(n) =~= bytes.take(n));
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (48 <= *byte <= 57),))]
#[expect(
    clippy::manual_is_ascii_check,
    reason = "Verus checks the ASCII bounds directly"
)]
pub(crate) fn is_digit(byte: &u8) -> bool {
    (b'0'..=b'9').contains(byte)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        Some(n) => bytes.len() > 0 && digits(bytes@) && number(bytes@) == n,
        None => bytes.len() == 0 || !digits(bytes@) || number(bytes@) > u64::MAX,
    },
))]
pub(crate) fn parse(bytes: &[u8]) -> Option<u64> {
    if bytes.is_empty() {
        return None;
    }
    let mut n = 0_u64;
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant digits(bytes@.take(iter.index())), number(bytes@.take(iter.index())) == n,
    ))]
    for &byte in bytes {
        if !is_digit(&byte) {
            return None;
        }
        proof! {
            let i = iter.index();
            assert(bytes@.take(i+1).drop_last() =~= bytes@.take(i));
            if digits(bytes@) { prefix_value(bytes@,i+1); }
        }
        n = n.checked_mul(10)?.checked_add(u64::from(byte - b'0'))?;
    }
    proof! { assert(bytes@.take(bytes.len() as int) =~= bytes@); }
    Some(n)
}

#[cfg(any(feature = "wrapper", verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures {
        let suffix = final(bytes)@.skip(old(bytes)@.len() as int);
        &&& final(bytes)@ == old(bytes)@ + suffix
        &&& suffix.len() > 0 && digits(suffix) && number(suffix) == n
        &&& (suffix[0] == b'0' ==> n == 0 && suffix.len() == 1)
    },
    decreases n,
))]
pub(crate) fn append(bytes: &mut Vec<u8>, n: u32) {
    if n >= 10 {
        append(bytes, n / 10);
    }
    proof_decl! { let ghost before = bytes@; }
    bytes.push(b'0' + (n % 10) as u8);
    proof! {
        let suffix = bytes@.skip(old(bytes)@.len() as int);
        let prior = before.skip(old(bytes)@.len() as int);
        broadcast use Seq::lemma_all_push;
        assert(suffix =~= prior.push((b'0' + n % 10) as u8));
        assert(suffix.drop_last() =~= prior);
        assert(bytes@ =~= old(bytes)@ + suffix);
        if n < 10 { assert(prior =~= Seq::<u8>::empty()); }
        assert(number(suffix) == number(prior)*10 + n % 10);
    }
}
