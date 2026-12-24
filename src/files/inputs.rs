//! Read and optionally stage an editor's chosen image after releasing the input.

use super::staged::{InputFiles, StoreError};
use crate::read_budget::{ReadError, read_regular};
#[cfg(verus_keep_ghost)]
use crate::{
    public_files::{Rewrite, rewritten},
    response_diagnostic::{Details, carries},
    response_open::RegularInput,
};
use std::{
    ffi::{CStr, OsStr},
    io,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The operation that prevented a staged rewrite from completing.
#[derive(Debug)]
pub enum RewriteError {
    /// The input was rejected before the editor ran.
    Read(ReadError),
    /// The editor failed on the complete input.
    Edit(io::Error),
    /// Storing the requested replacement failed.
    Store(StoreError),
}

#[cfg(verus_keep_ghost)]
pub(super) type Edit<E = io::Error> = Result<Option<Vec<u8>>, E>;

impl InputFiles {
    /// Read a regular input and stage the replacement returned by the editor.
    /// `Ok(None)` leaves the original argument in use. The read releases
    /// its input before calling the editor or dropping it unused on failure.
    ///
    /// # Errors
    /// Returns errors from reading the input, editing its bytes, or staging the replacement.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires forall|bytes:&[u8]| #[trigger] rewrite.requires((bytes,)),
        ensures rewritten(*old(self),*final(self),old(reader),final(reader),final(seen)@,final(ready)@,
            name,path,rewrite,r),
    ))]
    pub fn stage_rewrite<#[cfg(verus_keep_ghost)] K: Rewrite>(
        &mut self,
        name: &CStr,
        path: &OsStr,
        rewrite: impl FnOnce(&[u8]) -> io::Result<Option<Vec<u8>>>,
        #[cfg(verus_keep_ghost)] reader: &mut RegularInput<K>,
        #[cfg(verus_keep_ghost)] seen: &mut Ghost<RegularInput<K>>,
        #[cfg(verus_keep_ghost)] ready: &mut Ghost<K>,
    ) -> Result<Option<Vec<u8>>, RewriteError> {
        let mut remaining = usize::MAX;
        let read = with_actor!(reader, read_regular(path, &mut remaining));
        proof! { *seen=Ghost(*reader); }
        let input = match read {
            Ok(bytes) => bytes,
            Err(error) => {
                drop(rewrite);
                #[cfg(verus_keep_ghost)]
                reader.storage.after_editor(self, None);
                proof! {
                    *ready=Ghost(reader.storage);
                    assert(crate::response_open::read(old(reader),&seen@,path,usize::MAX,usize::MAX,Err(error)));
                }
                return Err(RewriteError::Read(error));
            }
        };
        let decision = rewrite(&input);
        // The editor (or its unused capture above) may have occupied the
        // descriptor the read just released. Allocate from the current table.
        #[cfg(verus_keep_ghost)]
        reader.storage.after_editor(self, Some(&input));
        proof! { *ready=Ghost(reader.storage); }
        let replacement = match decision {
            Err(error) => return Err(RewriteError::Edit(error)),
            Ok(None) => return Ok(None),
            Ok(Some(bytes)) => bytes,
        };
        match self.stage(
            #[cfg(verus_keep_ghost)]
            &mut reader.storage,
            name,
            &replacement,
        ) {
            Ok(path) => Ok(Some(path)),
            Err(error) => Err(RewriteError::Store(error)),
        }
    }
}

impl RewriteError {
    /// The original I/O error, if an operation supplied one.
    #[cfg_attr(verus_keep_ghost, verus_verify(dual_spec(original), open))]
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.original(),))]
    pub fn io_error(&self) -> Option<&io::Error> {
        match self {
            Self::Read(read) => read.io_error(),
            Self::Edit(e) | Self::Store(StoreError { source: e, .. }) => Some(e),
        }
    }

    /// Return the original I/O error or preserve a rejected input as its payload.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures match self.original() {
            Some(e) => r == *e,
            None => self matches Self::Read(read) && carries(r,read.classification(),Details::Read(read)),
        },
    ))]
    pub fn into_io_error(self) -> io::Error {
        match self {
            Self::Read(read) => read.into_io_error(),
            Self::Edit(e) | Self::Store(StoreError { source: e, .. }) => e,
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl std::fmt::Display for RewriteError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Read(read) => read.fmt(f),
            Self::Edit(e) | Self::Store(StoreError { source: e, .. }) => e.fmt(f),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl std::error::Error for RewriteError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        self.io_error().map(|e| e as _)
    }
}
