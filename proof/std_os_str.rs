//! Byte views for Unix strings at the pinned standard-library boundary.

use std::ffi::{OsStr, OsString};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use vstd::prelude::*;

verus! {
    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExOsStr(OsStr);

    // Import the owned type so the trait checker sees OsStr's ToOwned impl.
    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExOsString(OsString);

    // AsRef is generic in std, but these contracts use only its borrowed
    // identity conversion. User implementations can have arbitrary effects.
    #[verus::trusted]
    pub uninterp spec fn transparent_argument<S>(word: S) -> bool;

    #[verus::trusted]
    #[verifier::external_body]
    pub proof fn borrowed_argument(word: &OsStr)
        ensures transparent_argument(word),
    {}

    // Command accepts any AsRef<OsStr>. The adapter uses the borrowed OsStr
    // view below after calling from_bytes.
    #[verus::trusted]
    pub uninterp spec fn os_argument_bytes<S>(word: S) -> Seq<u8>;

    #[verus::trusted]
    pub open spec fn os_bytes(word: &OsStr) -> Seq<u8> {
        os_argument_bytes(word)
    }

    #[verus::trusted]
    pub uninterp spec fn os_owned_bytes(word: &OsString) -> Seq<u8>;

    #[verus::trusted]
    pub assume_specification<'a>[<OsStr as OsStrExt>::from_bytes](input: &'a [u8]) -> (r: &'a OsStr)
        ensures os_bytes(r) == input@;

    #[verus::trusted]
    pub assume_specification<'a>[<OsStr as OsStrExt>::as_bytes](input: &'a OsStr) -> (r: &'a [u8])
        ensures r@ == os_bytes(input);

    #[verus::trusted]
    pub assume_specification[<OsStr as ToOwned>::to_owned](input: &OsStr) -> (r: OsString)
        ensures os_owned_bytes(&r) == os_bytes(input);

    #[verus::trusted]
    pub assume_specification[OsString::as_os_str](input: &OsString) -> (r: &OsStr)
        ensures os_bytes(r) == os_owned_bytes(input);

    #[verus::trusted]
    pub assume_specification[<OsString as OsStringExt>::from_vec](input: Vec<u8>) -> (r: OsString)
        ensures os_owned_bytes(&r) == input@;

    #[verus::trusted]
    pub assume_specification[<OsString as OsStringExt>::into_vec](input: OsString) -> (r: Vec<u8>)
        ensures r@ == os_owned_bytes(&input);
}
