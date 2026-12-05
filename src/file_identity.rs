//! File identity and version evidence from a single Linux metadata observation.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) type FileIdentity = (u64, u64);

#[derive(Clone, Copy)]
pub(crate) struct Version {
    pub(crate) identity: FileIdentity,
    pub(crate) size: u64,
    pub(crate) modified: (i64, i64),
    pub(crate) changed: (i64, i64),
}

#[derive(Clone, Copy)]
pub(crate) struct Entry {
    pub(crate) version: Version,
    pub(crate) regular: bool,
    pub(crate) links: u64,
}

#[cfg(not(verus_keep_ghost))]
impl From<&std::fs::Metadata> for Entry {
    fn from(info: &std::fs::Metadata) -> Self {
        use std::os::unix::fs::MetadataExt;
        Self {
            version: Version {
                identity: (info.dev(), info.ino()),
                size: info.len(),
                modified: (info.mtime(), info.mtime_nsec()),
                changed: (info.ctime(), info.ctime_nsec()),
            },
            regular: info.is_file(),
            links: info.nlink(),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify(dual_spec, open))]
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == same_identity(left,right), result == (left == right),
))]
pub(crate) fn same_identity(left: FileIdentity, right: FileIdentity) -> bool {
    left.0 == right.0 && left.1 == right.1
}
