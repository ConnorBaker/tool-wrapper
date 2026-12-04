//! Incremental recognition of runs in the Nix base32 alphabet.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const HASH_LEN: usize = 32;

verus! {
    pub(super) open spec fn digit(b: u8) -> bool {
        b'0' <= b <= b'9' || b'a' <= b <= b'd' || b'f' <= b <= b'n'
            || b'p' <= b <= b's' || b'v' <= b <= b'z'
    }

    // HASH_LEN is an absorbing accepting state. A smaller state counts the
    // trailing consecutive base32 bytes since the most recent separator.
    pub(super) open spec fn step(run: nat, b: u8) -> nat {
        if run == HASH_LEN { run } else if digit(b) { run + 1 } else { 0 }
    }

    pub(super) open spec fn scan(run: nat, bytes: Seq<u8>) -> nat {
        bytes.fold_left(run, |n,b| step(n,b))
    }

    pub(super) open spec fn candidate_at(bytes: Seq<u8>, start: int) -> bool {
        0 <= start && start + HASH_LEN <= bytes.len()
        && bytes.subrange(start, start + HASH_LEN).all(|b| digit(b))
    }

    pub(super) open spec fn has_candidate(bytes: Seq<u8>) -> bool {
        exists|i:int| #[trigger] candidate_at(bytes,i)
    }

    // Below the accepting state the counter equals the entire trailing run.
    // At the accepting state at least one whole 32-byte window has matched.
    pub(super) proof fn scan_from_zero(bytes: Seq<u8>)
        ensures scan(0, bytes) <= HASH_LEN,
            (scan(0,bytes) == HASH_LEN) == has_candidate(bytes),
            scan(0,bytes) < HASH_LEN ==> {
                let start = bytes.len() - scan(0,bytes);
                &&& 0 <= start
                &&& forall|i:int| start <= i < bytes.len() ==> digit(#[trigger] bytes[i])
                &&& start > 0 ==> !digit(bytes[start-1])
            },
        decreases bytes.len(),
    {
        broadcast use vstd::seq::lemma_seq_subrange_composition;
        if bytes.len() == 0 {
            assert forall|i:int| !(#[trigger] candidate_at(bytes,i)) by {};
            return;
        }
        let prev = bytes.drop_last();
        let old = scan(0,prev);
        scan_from_zero(prev);
        if has_candidate(prev) {
            let i = choose|i:int| #[trigger] candidate_at(prev,i);
            assert(candidate_at(bytes,i));
        }
        if old < HASH_LEN && old+1 == HASH_LEN && digit(bytes.last()) {
            let start = bytes.len() - HASH_LEN;
            let window = bytes.subrange(start,bytes.len() as int);
            assert forall|j:int| 0 <= j < HASH_LEN implies digit(#[trigger] window[j]) by {
                if start+j < prev.len() { assert(window[j] == prev[start+j]); }
                else { assert(window[j] == bytes.last()); }
            }
            assert(candidate_at(bytes,bytes.len()-HASH_LEN));
        }
        if scan(0,bytes) < HASH_LEN {
            let trailing = bytes.len()-scan(0,bytes);
            assert forall|j:int| trailing <= j < bytes.len() implies digit(#[trigger] bytes[j]) by {
                if j < prev.len() { assert(prev[j] == bytes[j]); } else { assert(bytes[j] == bytes.last()); }
            }
            if trailing > 0 && trailing-1 < prev.len() { assert(prev[trailing-1] == bytes[trailing-1]); }
            assert forall|start:int| !(#[trigger] candidate_at(bytes,start)) by {
                if candidate_at(bytes,start) {
                    if start + HASH_LEN < bytes.len() {
                        assert(candidate_at(prev,start));
                    } else {
                        let window = bytes.subrange(start,start+HASH_LEN);
                        assert(digit(window[HASH_LEN-1]));
                        let barrier = prev.len() - old - 1;
                        assert(start <= barrier < bytes.len());
                        assert(digit(window[barrier-start]));
                    }
                }
            }
        }
    }

    pub(super) proof fn scan_join(run: nat, a: Seq<u8>, b: Seq<u8>)
        ensures scan(run, a + b) == scan(scan(run, a), b),
    {
        let joined = a + b;
        joined.lemma_fold_left_split(run, |n,b| step(n,b), a.len() as int);
        assert(joined.take(a.len() as int) =~= a);
        assert(joined.skip(a.len() as int) =~= b);
    }

    proof fn accepted(bytes: Seq<u8>)
        ensures scan(HASH_LEN as nat, bytes) == HASH_LEN,
        decreases bytes.len(),
    {
        if bytes.len() > 0 { accepted(bytes.drop_last()); }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == digit(byte)))]
pub(super) const fn is_base32(byte: u8) -> bool {
    matches!(byte, b'0'..=b'9' | b'a'..=b'd' | b'f'..=b'n' | b'p'..=b's' | b'v'..=b'z')
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires *old(run) < HASH_LEN,
    ensures *final(run) == scan(*old(run) as nat, bytes@),
        result == (*final(run) == HASH_LEN),
        *final(run) <= HASH_LEN,
        *old(run) == 0 ==> result == has_candidate(bytes@),
))]
pub(super) fn scan_candidates(bytes: &[u8], run: &mut usize) -> bool {
    proof! { if *run == 0 { scan_from_zero(bytes@); } }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant *run < HASH_LEN,
            *old(run) == 0 ==> (scan(0,bytes@) == HASH_LEN) == has_candidate(bytes@),
            *run == scan(*old(run) as nat, bytes@.take(iter.index())),
    ))]
    for &byte in bytes {
        *run = if is_base32(byte) { *run + 1 } else { 0 };
        proof_decl! { let ghost end = iter.index() + 1; }
        proof! {
            assert(bytes@.take(end).drop_last() =~= bytes@.take(iter.index()));
        }
        if *run == HASH_LEN {
            proof! {
                let prefix = bytes@.take(end);
                let tail = bytes@.skip(end);
                assert(prefix + tail =~= bytes@);
                scan_join(*old(run) as nat, prefix, tail);
                accepted(tail);
            }
            return true;
        }
    }
    proof! { assert(bytes@.take(bytes.len() as int) =~= bytes@); }
    false
}
