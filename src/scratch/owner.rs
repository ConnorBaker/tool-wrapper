//! The path and open file carried from acquisition through command retirement.
#[cfg(verus_keep_ghost)]
use super::{
    ReleaseKernel, Target,
    cleanup::{self, ScratchRelease},
    public,
};
#[cfg(not(verus_keep_ghost))]
use super::{ScratchFailure, ScratchRelease, cleanup};
#[cfg(verus_keep_ghost)]
use crate::native_diagnostic::Actor;
#[cfg(verus_keep_ghost)]
use crate::prepare::ScratchFailure;
use std::fs::File;
use std::os::unix::ffi::OsStrExt;
use std::path::{Path, PathBuf};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Acquisition failure with the attempted path and the original cause.
#[derive(Debug)]
pub struct ScratchAcquireError {
    /// Anchored path, or the supplied path if validation or anchoring failed.
    pub path: PathBuf,
    /// The domain rejection or original operating-system error.
    pub reason: ScratchFailure,
}

/// A private scratch directory held open and locked for an invocation.
pub struct ScratchDirectory {
    pub(super) path: PathBuf,
    pub(super) lease: Option<File>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@==crate::std_path::spelling(path),))]
pub(super) fn bytes(path: &Path) -> &[u8] {
    path.as_os_str().as_bytes()
}

impl ScratchDirectory {
    /// Return the anchored path to pass to the tool.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures crate::std_path::spelling(r)==self.path_bytes(),))]
    pub fn path(&self) -> &Path {
        self.path.as_path()
    }

    /// Return the open directory lock that may be inherited by the tool.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures match (self.held_lease(),r) {
        (Some(h),Some(b))=>h==*b, (None,None)=>true, _=>false,
    },))]
    pub const fn lease(&self) -> Option<&File> {
        self.lease.as_ref()
    }

    /// Release this invocation's lease and report whether cleanup was possible.
    /// Keep path bindings stable during recursive removal, as on drop.
    #[must_use]
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.releasable(&io),
        ensures self.released(&io,&final(after)@,target,r),
    ))]
    pub fn release<#[cfg(verus_keep_ghost)] K: ReleaseKernel + Actor>(
        mut self,
        #[cfg(verus_keep_ghost)] mut io: K,
        #[cfg(verus_keep_ghost)] target: Target,
        #[cfg(verus_keep_ghost)] after: &mut Ghost<K>,
    ) -> ScratchRelease {
        let Some(report) = with_actor!(
            (&mut io, target),
            cleanup::release_owned(self.path.as_path(), &mut self.lease)
        ) else {
            unreachable!("acquisition always returns a live lease")
        };
        // Rust drops the consumed directory here, after its slot was taken.
        #[cfg(verus_keep_ghost)]
        public::finish_release(self, io, target, after);
        report
    }
}
