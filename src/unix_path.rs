//! Byte-exact Unix path construction shared by the wrapper and response-file adapters.

use std::{ffi::OsStr, os::unix::ffi::OsStrExt, path::Path};

#[cfg(verus_keep_ghost)]
use crate::path_coordinates::{name_bytes, parent_bytes, rooted};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    #[verus::trusted]
    pub open spec fn prefix(dir: Seq<u8>) -> Seq<u8> {
        if dir.len() == 0 || dir.last() == b'/' { dir } else { dir.push(b'/') }
    }

    // Linux gives '/' and exactly two leading slashes the same root.
    pub(crate) open spec fn entry_spelling(path: Seq<u8>, parent: Seq<u8>, name: Seq<u8>) -> bool {
        path == prefix(parent) + name
            || (parent.len() == 1 && parent[0] == b'/' && path == parent + parent + name)
    }

}

// The pinned Rust std provides the byte view for both path operations.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures match result { Some(name) => Some(name@), None => None } == name_bytes(path@),
))]
pub(crate) fn file_name(path: &[u8]) -> Option<&[u8]> {
    let path = OsStr::from_bytes(path);
    proof! { crate::std_os_str::borrowed_argument(path); }
    let name = Path::new(path).file_name()?;
    Some(name.as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires rooted(path@) || name_bytes(path@) is Some,
    ensures match result { Some(parent) => Some(parent@), None => None } == parent_bytes(path@),
        result matches Some(parent) ==> parent.len() < path.len() && rooted(parent@) == rooted(path@)
            && parent@ == path@.take(parent.len() as int),
))]
pub(crate) fn parent(path: &[u8]) -> Option<&[u8]> {
    let path = OsStr::from_bytes(path);
    proof! { crate::std_os_str::borrowed_argument(path); }
    let parent = Path::new(path).parent()?;
    Some(parent.as_os_str().as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result@ == prefix(dir@),
))]
pub(crate) fn directory_prefix(dir: &[u8]) -> Vec<u8> {
    let mut path = Vec::new();
    path.extend_from_slice(dir);
    if !dir.is_empty() && dir.last() != Some(&b'/') {
        path.push(b'/');
    }
    path
}

// Keep the original spelling of every component, including '..' after a symlink.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures match (base,result) {
        (None,None) => true,
        (Some(dir),Some(full)) => (path.len() == 0 || path@[0] != b'/') &&
            full@ == (if dir.len() == 0 || dir@.last() == b'/' {dir@} else {dir@.push(b'/')}) + path@,
        (Some(_),None) => path.len() > 0 && path@[0] == b'/',
        _ => false,
    },
))]
pub(crate) fn rebase(base: Option<&[u8]>, path: &[u8]) -> Option<Vec<u8>> {
    let dir = base?;
    if path.first() == Some(&b'/') {
        return None;
    }
    let mut full = directory_prefix(dir);
    full.extend_from_slice(path);
    Some(full)
}

// An empty direct-output argument stays empty so preflight reports the original path error.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r@ == match cwd {
        Some(dir) if path.len() > 0 && path@[0] != b'/' => prefix(dir@) + path@,
        _ => path@,
    },
))]
pub(crate) fn output_path(cwd: Option<&[u8]>, path: Vec<u8>) -> Vec<u8> {
    if path.is_empty() {
        return path;
    }
    match rebase(cwd, &path) {
        Some(resolved) => resolved,
        None => path,
    }
}
