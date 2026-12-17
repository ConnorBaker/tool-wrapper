//! Native directory listing operations used by scratch preparation.

use std::ffi::OsString;
use std::fs::{DirEntry, ReadDir};
use std::io;
use std::os::unix::ffi::OsStringExt;
use std::path::PathBuf;

#[cfg(verus_keep_ghost)]
use super::prepare::component;
#[cfg(verus_keep_ghost)]
use crate::{
    std_os_str::os_owned_bytes,
    std_path::{path_bytes, spelling},
    unix_path::prefix,
};
#[cfg(verus_keep_ghost)]
use std::path::Path;
#[cfg(verus_keep_ghost)]
pub(super) use std_contracts::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    #[verus::trusted]
    mod std_contracts {
        use super::*;

        // These types represent the Unix std boundary. Keep the pathname once:
        // std puts the spelling into the stream and copies it into entry paths.
        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExCursor(ReadDir);

        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExEntry(DirEntry);

        #[verifier::external_type_specification]
        #[verifier::external_body]
        pub struct ExError(io::Error);

        pub uninterp spec fn origin(cursor: &ReadDir) -> Seq<u8>;
        pub uninterp spec fn entry_origin(entry: &DirEntry) -> Seq<u8>;
        pub uninterp spec fn entry_name(entry: &DirEntry) -> Seq<u8>;
        pub uninterp spec fn observed_next(
            before: &ReadDir, after: &ReadDir, reply: Option<io::Result<DirEntry>>,
        ) -> bool;

        pub assume_specification[ Path::read_dir ](path: &Path) -> (r: io::Result<ReadDir>)
            ensures r matches Ok(cursor) ==> origin(&cursor) == spelling(path),
        ;

        pub assume_specification[ <ReadDir as Iterator>::next ](cursor: &mut ReadDir)
            -> (r: Option<io::Result<DirEntry>>)
            ensures origin(final(cursor)) == origin(old(cursor)),
                observed_next(old(cursor), final(cursor), r),
                r matches Some(Ok(entry)) ==> entry_origin(&entry) == origin(old(cursor)) &&
                    component(entry_name(&entry)),
        ;

        pub assume_specification[ DirEntry::file_name ](entry: &DirEntry) -> (r: OsString)
            ensures os_owned_bytes(&r) == entry_name(entry),
        ;

        pub assume_specification[ DirEntry::path ](entry: &DirEntry) -> (r: PathBuf)
            ensures path_bytes(&r) == prefix(entry_origin(entry)) + entry_name(entry),
        ;
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r matches Ok((stream, directory)) ==> origin(&stream) == path@ && path_bytes(&directory)==path@,
))]
pub(super) fn open(path: Vec<u8>) -> io::Result<(ReadDir, PathBuf)> {
    let directory = PathBuf::from(OsString::from_vec(path));
    let stream = directory.as_path().read_dir()?;
    Ok((stream, directory))
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    origin(final(cursor)) == origin(old(cursor)),
    match r {
        Ok(Some((entry, name))) => observed_next(old(cursor), final(cursor), Some(Ok(entry))) &&
            entry_origin(&entry) == origin(old(cursor)) && entry_name(&entry) == name@ && component(name@),
        Ok(None) => observed_next(old(cursor), final(cursor), None),
        Err(error) => observed_next(old(cursor), final(cursor), Some(Err(error))),
    },
))]
pub(super) fn next(cursor: &mut ReadDir) -> io::Result<Option<(DirEntry, Vec<u8>)>> {
    match <ReadDir as Iterator>::next(cursor) {
        Some(Ok(entry)) => {
            let name = entry.file_name().into_vec();
            Ok(Some((entry, name)))
        }
        Some(Err(error)) => Err(error),
        None => Ok(None),
    }
}

#[inline]
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    path_bytes(&r) == prefix(entry_origin(entry)) + entry_name(entry),
))]
pub(super) fn entry_path(entry: &DirEntry) -> PathBuf {
    entry.path()
}
