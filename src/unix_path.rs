//! Byte-exact Unix path construction shared by the wrapper and response-file adapters.

use std::{
    ffi::OsStr,
    os::unix::ffi::{OsStrExt, OsStringExt},
    path::{Path, PathBuf},
};

#[cfg(verus_keep_ghost)]
use crate::path_coordinates::{name_bytes, parent_bytes, rooted};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

verus! {
    #[verus::trusted]
    pub open spec fn prefix(dir: Seq<u8>) -> Seq<u8> {
        if dir.len() == 0 || dir.last() == b'/' { dir } else { dir.push(b'/') }
    }

    pub(crate) open spec fn rebased(base:Option<Seq<u8>>,path:Seq<u8>) -> Option<Seq<u8>> {
        match base {
            Some(dir) if !rooted(path) => Some(prefix(dir)+path),
            _ => None,
        }
    }

    // Linux gives '/' and exactly two leading slashes the same root.
    pub(crate) open spec fn entry_spelling(path: Seq<u8>, parent: Seq<u8>, name: Seq<u8>) -> bool {
        path == prefix(parent) + name
            || (parent.len() == 1 && parent[0] == b'/' && path == parent + parent + name)
    }

}

verus! {
    #[verus::trusted]
    pub(crate) open spec fn cwd_sample(sample:Option<Result<Seq<u8>,i32>>) -> Seq<Result<Seq<u8>,i32>> {
        match sample { Some(result) => seq![result], None => Seq::empty() }
    }

    pub(crate) const EMPTY_PATH_MESSAGE: &str = "cannot make an empty path absolute";

    #[verus::trusted(spec)]
    pub(crate) open spec fn absolute_reply(input:Seq<u8>,samples:Seq<Result<Seq<u8>,i32>>,
        result:std::io::Result<Seq<u8>>) -> bool {
        use crate::path_coordinates::{self, ResolveError, bare_name, final_name, terminal};
        &&& samples.len() == 1 ==> crate::public_files::cwd_report(samples[0])
        &&& path_coordinates::resolved_bytes(input,samples) matches Some(expected)
        &&& match result {
            Ok(bytes) => {
                &&& expected == Ok(bytes)
                &&& rooted(bytes)
                &&& forall|at:int| terminal(input,at) && bare_name(input.skip(at)) ==>
                    #[trigger] final_name(bytes,input.skip(at))
            },
            Err(error) => match crate::std_command::errno(&error) {
                Some(errno) => expected == Err(ResolveError::CurrentDirectory(errno)),
                None => expected == Err(ResolveError::EmptyPath) &&
                    crate::response_diagnostic::simple_message(&error) ==
                        Some((crate::response_diagnostic::Category::InvalidInput, EMPTY_PATH_MESSAGE.spec_bytes())),
            },
        }
    }
}

// The erased sample belongs to this call's std current_dir, when reached.
// The returned error and normalized PathBuf are the actual std results.
#[cfg_attr(verus_keep_ghost, verifier::external_body)]
#[cfg_attr(verus_keep_ghost, verus::trusted)]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    absolute_reply(path@,cwd_sample(final(sample)@),match r {
        Ok(path) => Ok(crate::std_path::path_bytes(&path)),
        Err(error) => Err(error),
    }),
))]
pub(crate) fn absolute(
    path: &[u8],
    #[cfg(verus_keep_ghost)] sample: &mut Ghost<Option<Result<Seq<u8>, i32>>>,
) -> std::io::Result<PathBuf> {
    std::path::absolute(OsStr::from_bytes(path))
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    absolute_reply(path@,final(reports)@,match r {
        Ok(bytes) => Ok(bytes@),
        Err(error) => Err(error),
    }),
))]
pub(crate) fn absolute_bytes(
    path: &[u8],
    #[cfg(verus_keep_ghost)] reports: &mut Ghost<Seq<Result<Seq<u8>, i32>>>,
) -> std::io::Result<Vec<u8>> {
    #[cfg(verus_keep_ghost)]
    let mut sample = verus_exec_expr!(Ghost(None));
    let result = absolute(
        path,
        #[cfg(verus_keep_ghost)]
        &mut sample,
    );
    proof! { *reports = Ghost(cwd_sample(sample@)); }
    Ok(result?.into_os_string().into_vec())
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
    ensures match result { Some(p) => Some(p@), None => None }
        == rebased(match base { Some(dir) => Some(dir@), None => None },path@),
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
