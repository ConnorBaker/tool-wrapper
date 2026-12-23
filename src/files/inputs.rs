//! Compose regular input reads and anonymous file ownership for the public helpers.

use super::staged::{self, InputFiles, StoreError};
use crate::read_budget::ReadError;
#[cfg(verus_keep_ghost)]
use crate::response_diagnostic::{Details, carries};
use std::ffi::CStr;
use std::fs::File;
use std::io;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use {
    super::staged::OpenFile,
    crate::{
        native_commit::current_slots as table,
        native_direct_output::PathIo,
        response_stage::{copied, created},
    },
};

pub(super) use staged::ReservedInput;

verus! {
    pub(super) open spec fn reserved<D:PathIo>(
        storage:&D, end:&D, name: &CStr, before:Seq<File>, after:Seq<File>,
        r:ReservedInput,
    ) -> bool {
        match r {
            Err(e) => after == before && staged::store_error(storage,end,name,None,e),
            Ok((path, writer)) => {
                let retained = after.last();
                &&& after == before.push(retained)
                &&& !table(storage).contains_key(writer.slot())
                &&& !table(storage).contains_key(retained.slot())
                &&& exists|made:D| #[trigger] created(storage,&made,name,Ok(writer))
                    && copied(&made,end,&writer,Ok(retained))
                &&& staged::names_slot(path@,retained.slot()) && staged::duplicate_of(&writer,&retained)
                &&& writer.close_on_exec() && writer.bytes().len() == 0 && writer.offset() == 0
            },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures reserved(old(storage),final(storage),name,old(files)@,final(files)@,r),
))]
pub(super) fn reserve<#[cfg(verus_keep_ghost)] D: PathIo>(
    #[cfg(verus_keep_ghost)] storage: &mut D,
    files: &mut Vec<File>,
    name: &CStr,
) -> ReservedInput {
    let file = with_actor!(storage, staged::create_input(name))?;
    proof! { assert(created(old(storage),storage,name,Ok(file))); }
    let copied = with_actor!(storage, staged::register_duplicate(files, file));
    proof! { if copied is Err { assert(table(storage) =~= table(old(storage))); } }
    copied
}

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

pub(super) type Edit<E = io::Error> = Result<Option<Vec<u8>>, E>;

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn after_read<D:PathIo,C:FnOnce(&[u8])->Edit>(
        files:InputFiles, out:InputFiles, ready:&D, end:&D, name: &CStr,
        read:Result<Seq<u8>,ReadError>, editor:C, r:Edit<RewriteError>,
    ) -> bool {
        match read {
            Err(e) => out==files && end==ready && r==Err(RewriteError::Read(e)),
            Ok(bytes) => exists|input:&[u8],decision:Edit|
                input@==bytes && #[trigger] editor.ensures((input,),decision) && match decision {
                    Err(e) => r==Err(RewriteError::Edit(e)) && out==files && end==ready,
                    Ok(None) => r==Ok(None) && out==files && end==ready,
                    Ok(Some(image)) => match r {
                        Ok(Some(p)) => staged::registered(ready,end,name,files.0@,out.0@,image@,p@),
                        Err(RewriteError::Store(e)) => out.0@==files.0@ && staged::store_error(ready,end,name,Some(image@),e),
                        _ => false,
                    },
                },
        }
    }
}

// Both invoking and discarding the editor may change the descriptor table.
// Sample the table after its return, before allocating a replacement.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|bytes:&[u8]| #[trigger] rewrite.requires((bytes,)),
        forall|used:&mut D, input:Option<&[u8]>| #[trigger] observe.requires((used,old(files),input)),
    ensures after_read(*old(files),*final(files),&final(ready)@,final(storage),name,
            match read { Ok(bytes) => Ok(bytes@), Err(e) => Err(e) },rewrite,r),
        exists|used:&mut D,input:Option<&[u8]>| *used==*old(storage) && *final(used)==final(ready)@
            && #[trigger] observe.ensures((used,old(files),input),())
            && match read {
                Ok(bytes) => input matches Some(b) && b@==bytes@, Err(_) => input is None,
            },
))]
pub(super) fn stage_replacement<#[cfg(verus_keep_ghost)] D: PathIo, C: FnOnce(&[u8]) -> Edit>(
    #[cfg(verus_keep_ghost)] storage: &mut D,
    files: &mut InputFiles,
    name: &CStr,
    read: Result<Vec<u8>, ReadError>,
    rewrite: C,
    #[cfg(verus_keep_ghost)] observe: impl FnOnce(&mut D, &InputFiles, Option<&[u8]>),
    #[cfg(verus_keep_ghost)] ready: &mut Ghost<D>,
) -> Edit<RewriteError> {
    let input = match read {
        Ok(bytes) => bytes,
        Err(error) => {
            drop(rewrite);
            #[cfg(verus_keep_ghost)]
            observe(storage, files, None);
            proof! { *ready=Ghost(*storage); }
            return Err(RewriteError::Read(error));
        }
    };
    let decision = rewrite(&input);
    #[cfg(verus_keep_ghost)]
    observe(storage, files, Some(&input));
    proof! { *ready=Ghost(*storage); }
    let replacement = match decision {
        Err(error) => return Err(RewriteError::Edit(error)),
        Ok(None) => return Ok(None),
        Ok(Some(bytes)) => bytes,
    };
    match with_actor!(storage, staged::store(&mut files.0, name, &replacement)) {
        Ok(path) => Ok(Some(path)),
        Err(error) => Err(RewriteError::Store(error)),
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
