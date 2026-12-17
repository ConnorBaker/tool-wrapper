//! File identity and version evidence from a single Linux metadata observation.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) type FileIdentity = (u64, u64);

/// Length and identity recorded by a single Linux file status observation.
#[derive(Clone, Copy, Debug)]
pub struct Version {
    pub(crate) identity: FileIdentity,
    pub(crate) size: u64,
    pub(crate) modified: (i64, i64),
    pub(crate) changed: (i64, i64),
}

verus! {
    impl Version {
        pub open(crate) spec fn sampled_identity(&self) -> (u64, u64) { self.identity }
        pub open(crate) spec fn sampled_length(&self) -> u64 { self.size }
    }
}

impl Version {
    /// The observed file's device and inode numbers.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.sampled_identity(),))]
    pub const fn identity(&self) -> (u64, u64) {
        self.identity
    }

    /// The length in bytes reported by that observation.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.sampled_length(),))]
    pub const fn len(&self) -> u64 {
        self.size
    }

    /// Whether that observation reported zero bytes.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (self.sampled_length() == 0),))]
    pub const fn is_empty(&self) -> bool {
        self.size == 0
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Entry {
    pub(crate) version: Version,
    pub(crate) regular: bool,
    pub(crate) links: u64,
}

impl Entry {
    #[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == self.regular,))]
    pub(crate) fn is_regular(self) -> bool {
        self.regular
    }
}

#[cfg(not(verus_keep_ghost))]
impl Entry {
    pub(crate) fn at(
        dir: impl std::os::fd::AsFd,
        path: impl rustix::path::Arg,
    ) -> std::io::Result<Self> {
        use rustix::fs::{AtFlags, statat};
        statat(dir, path, AtFlags::SYMLINK_NOFOLLOW)
            .map(Self::from_stat)
            .map_err(Into::into)
    }

    pub(crate) fn follow(path: &[u8]) -> std::io::Result<Self> {
        use rustix::fs::{AtFlags, CWD, statat};
        statat(CWD, path, AtFlags::empty())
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
