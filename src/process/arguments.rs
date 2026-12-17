//! Capture the Unix argument cursor once and preserve every word's bytes.

#[cfg(verus_keep_ghost)]
use crate::{native_arguments::byte_words, std_os_str::os_owned_bytes};
use std::{env, os::unix::ffi::OsStringExt};
#[cfg(verus_keep_ghost)]
use std::{env::ArgsOs, ffi::OsString};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {
    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExArgsOs(ArgsOs);

    // The stable initialized argv sampled by the standard library at entry.
    #[verus::trusted]
    pub uninterp spec fn sampled_words() -> Seq<Seq<u8>>;

    #[verus::trusted]
    pub assume_specification[env::args_os]() -> (r: ArgsOs)
        ensures r.obeys_prophetic_iter_laws(),
            r.remaining().map_values(|word: OsString| os_owned_bytes(&word)) == sampled_words(),
            r.decrease() == Some(sampled_words().len());
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r.0 {
        None => sampled_words().len() == 0 && r.1.len() == 0,
        Some(first) => sampled_words() == seq![first@] + byte_words(r.1@),
    },
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(super) fn capture() -> (Option<Vec<u8>>, Vec<Vec<u8>>) {
    let mut original = env::args_os();
    let Some(first) = original.next() else {
        return (None, Vec::new());
    };
    let first = first.into_vec();
    let mut args = Vec::new();
    proof_decl! {
        let ghost items = original.remaining();
        let ghost bytes = items.map_values(|word: OsString| os_owned_bytes(&word));
    }
    proof! { assert(byte_words(args@) =~= bytes.take(0)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(iter =>
        invariant iter.iter.obeys_prophetic_iter_laws(), iter.seq() == items,
            byte_words(args@) == bytes.take(iter.index()),
        ensures byte_words(args@) == bytes,
    ))]
    for word in original {
        proof_decl! { let ghost i = iter.index(); }
        args.push(word.into_vec());
        proof! {
            assert(word == items[i]);
            assert(byte_words(args@).last() == bytes[i]);
            assert(byte_words(args@) =~= bytes.take(i+1));
        }
    }
    proof! { assert(seq![first@] + byte_words(args@) =~= sampled_words()); }
    (Some(first), args)
}
