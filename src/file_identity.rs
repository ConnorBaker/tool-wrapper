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
impl Entry {
    pub(crate) fn at(path: &std::path::Path) -> std::io::Result<Self> {
        use rustix::fs::{AtFlags, CWD, statat};
        statat(CWD, path, AtFlags::SYMLINK_NOFOLLOW)
            .map(Self::from_stat)
            .map_err(Into::into)
    }

    pub(crate) fn from_file(file: &std::fs::File) -> std::io::Result<Self> {
        rustix::fs::fstat(file)
            .map(Self::from_stat)
            .map_err(Into::into)
    }

    // Rustix stat uses architecture-specific integer aliases.
    #[allow(clippy::unnecessary_cast)]
    fn from_stat(info: rustix::fs::Stat) -> Self {
        use rustix::fs::FileType;
        Self {
            version: Version {
                identity: (info.st_dev as u64, info.st_ino as u64),
                size: info.st_size as u64,
                modified: (info.st_mtime as i64, info.st_mtime_nsec as i64),
                changed: (info.st_ctime as i64, info.st_ctime_nsec as i64),
            },
            regular: FileType::from_raw_mode(info.st_mode) == FileType::RegularFile,
            links: info.st_nlink as u64,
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
