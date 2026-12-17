//! Byte coordinates at the pinned Unix standard-library path boundary.

use crate::path_coordinates::{name_bytes, parent_bytes, rooted, unix_components};
use crate::std_os_str::{os_argument_bytes, os_bytes, os_owned_bytes, transparent_argument};
use std::ffi::{OsStr, OsString};
use std::path::{Iter, Path, PathBuf};
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

verus! {
    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExPath(Path);

    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExPathBuf(PathBuf);

    #[verus::trusted]
    pub uninterp spec fn spelling(path: &Path) -> Seq<u8>;

    #[verus::trusted]
    pub uninterp spec fn path_bytes(path: &PathBuf) -> Seq<u8>;

    #[verus::trusted]
    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExPathIter<'a>(Iter<'a>);

    #[verus::trusted(spec)]
    pub open spec fn components(path: &Path) -> Seq<Seq<u8>> {
        unix_components(spelling(path))
    }

    #[verus::trusted(spec)]
    #[verifier::prophetic]
    pub open spec fn remaining(iter: &Iter<'_>) -> Seq<Seq<u8>> {
        iter.remaining().map_values(|name: &OsStr| os_bytes(name))
    }

    #[verus::trusted]
    pub assume_specification<'a>[Path::iter](path: &'a Path) -> (r: Iter<'a>)
        ensures r.obeys_prophetic_iter_laws(), remaining(&r) == components(path),
            r.decrease() == Some(components(path).len()),
    ;

    #[verus::trusted]
    pub assume_specification[<PathBuf as From<OsString>>::from](name: OsString) -> (r: PathBuf)
        ensures path_bytes(&r) == os_owned_bytes(&name),
    ;

    #[verus::trusted]
    pub assume_specification[PathBuf::as_path](path: &PathBuf) -> (r: &Path)
        ensures spelling(r) == path_bytes(path),
    ;

    #[verus::trusted]
    pub assume_specification<'a, S: AsRef<OsStr> + ?Sized>[Path::new::<S>](input: &'a S) -> (r: &'a Path)
        requires transparent_argument(input),
        ensures spelling(r) == os_argument_bytes(input),
    ;

    #[verus::trusted]
    pub assume_specification[Path::as_os_str](path: &Path) -> (r: &OsStr)
        ensures os_bytes(r) == spelling(path),
    ;

    #[verus::trusted]
    pub assume_specification[Path::file_name](path: &Path) -> (r: Option<&OsStr>)
        ensures match r { Some(name) => Some(os_bytes(name)), None => None } == name_bytes(spelling(path)),
    ;

    #[verus::trusted]
    pub assume_specification[Path::parent](path: &Path) -> (r: Option<&Path>)
        requires rooted(spelling(path)) || name_bytes(spelling(path)) is Some,
        ensures match r { Some(parent) => Some(spelling(parent)), None => None } == parent_bytes(spelling(path)),
            r matches Some(parent) ==> spelling(parent).len() < spelling(path).len()
                && rooted(spelling(parent)) == rooted(spelling(path))
                && spelling(parent) == spelling(path).take(spelling(parent).len() as int),
    ;
}
