//! Recognize a bare hash or the hash-name component below a lexical store prefix.

#[cfg(verus_keep_ghost)]
use super::scan::digit;
use super::scan::{HASH_LEN, is_base32};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {
    pub(super) open spec fn valid(bytes: Seq<u8>) -> bool {
        bytes.len() == HASH_LEN && bytes.all(|b| digit(b))
    }

    pub(super) open spec fn item_hash(bytes: Seq<u8>) -> Option<Seq<u8>> {
        if bytes.len() > HASH_LEN + 1 && bytes[HASH_LEN as int] == b'-' && valid(bytes.take(HASH_LEN as int)) {
            Some(bytes.take(HASH_LEN as int))
        } else { None }
    }
}

/// Locate the first byte outside the Nix base32 alphabet.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        None => bytes@.all(|b| digit(b)),
        Some(i) => i < bytes.len() && !digit(bytes@[i as int])
            && forall|j:int| 0 <= j < i ==> digit(#[trigger] bytes@[j]),
    },
))]
pub(super) fn first_non_digit(bytes: &[u8]) -> Option<usize> {
    bytes.iter().position({
        #[cfg_attr(verus_keep_ghost, verus_spec(r: bool => ensures r == !digit(*byte),))]
        |byte: &u8| !is_base32(*byte)
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r { Some(hash) => valid(bytes@) && hash@ == bytes@, None => !valid(bytes@) },
))]
pub(super) fn bare(bytes: &[u8]) -> Option<[u8; HASH_LEN]> {
    if bytes.len() != HASH_LEN || first_non_digit(bytes).is_some() {
        return None;
    }
    let mut hash = [0; HASH_LEN];
    hash.copy_from_slice(bytes);
    Some(hash)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires tail.obeys_prophetic_iter_laws(),
    ensures (match r { Some(hash) => Some(hash@), None => None }) == match first {
            Some(bytes) if !tail.remaining().contains(true) => item_hash(bytes@),
            _ => None,
        },
        // A lazy iterator only establishes the values of the items it produces.
        first is Some ==> if tail.remaining().contains(true) {
            exists|i:int| 0 <= i < tail.remaining().len() && #[trigger] tail.produces()[i] && tail.remaining()[i]
        } else { tail.produces().all(|p| p) },
))]
pub(super) fn from_components(
    first: Option<&[u8]>,
    mut tail: impl Iterator<Item = bool>,
) -> Option<[u8; HASH_LEN]> {
    let item = first?;
    proof_decl! {
        let ghost parents = tail.remaining();
        let ghost produces = tail.produces();
    }
    let contains_parent = tail.any({
        #[cfg_attr(verus_keep_ghost, verus_spec(r: bool => ensures r == is_parent,))]
        |is_parent: bool| is_parent
    });
    proof! {
        if contains_parent {
            let at = parents.len() - tail.remaining().len() - 1;
            assert(produces.take(at+1)[at]);
            assert(parents[at] && produces[at]);
        } else {
            assert(produces.take(parents.len() as int) =~= produces);
        }
        assert(contains_parent == parents.contains(true));
    }
    if contains_parent || item.len() <= HASH_LEN + 1 || item[HASH_LEN] != b'-' {
        return None;
    }
    bare(&item[..HASH_LEN])
}
