//! Establish the file and byte length available to a positioned artifact edit.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::file_identity::{StatusSource, status};
#[cfg(verus_keep_ghost)]
use crate::{
    artifact_positioned_file::{appends, flag_call},
    artifact_storage::{FileStorage, Storage},
    installed_open::{abi, slot},
    native_artifact::{APPEND, Error},
    native_commit::{Abi, Reply, current_slots, retains, unchanged_slots},
    native_direct_output::{PathIo, stat_fd},
    native_metadata::{regular, sampled},
    native_publication_io::{History, installed_files::project},
};
use std::fs::File;
#[cfg(not(verus_keep_ghost))]
use {
    super::{
        positioned_file::appends,
        storage::{FileStorage, Storage},
    },
    std::{
        convert::identity as project,
        io::{Error, ErrorKind},
    },
};

#[cfg(not(verus_keep_ghost))]
fn not_regular() -> Error {
    Error::new(ErrorKind::InvalidInput, "artifact requires a regular file")
}
#[cfg(not(verus_keep_ghost))]
fn append() -> Error {
    Error::new(
        ErrorKind::InvalidInput,
        "positioned artifact edits require append mode to be disabled",
    )
}
#[cfg(not(verus_keep_ghost))]
fn changed_length() -> Error {
    Error::other("the artifact length changed before editing")
}

verus! {
    fn not_regular() -> (e:Error) ensures e == Error::NotRegular { Error::NotRegular }
    fn append() -> (e:Error) ensures e == Error::Append { Error::Append }
    fn changed_length() -> (e:Error) ensures e == Error::ChangedLength { Error::ChangedLength }

    pub(crate) open spec fn admitted(
        target:Abi, start:nat, log:History, fd:i32, expected:Option<u64>, result:Result<u64,Error>,
    ) -> bool {
        &&& start < log.len() && log[start as int].0 == stat_fd(target,fd)
        &&& match log[start as int].1 {
            Reply::Error(e) => log.len() == start+1 && result == Err(Error::Os(e)),
            Reply::Metadata(stat) => if !regular(&stat) {
                log.len() == start+1 && result == Err(Error::NotRegular)
            } else {
                &&& log.len() == start+2 && log.last().0 == flag_call(target,fd)
                &&& match log.last().1 {
                    Reply::Error(e) => result == Err(Error::Os(e)),
                    Reply::Flags(bits) => result == if bits & APPEND != 0 { Err(Error::Append) }
                        else if expected is Some && expected != Some(stat.size) { Err(Error::ChangedLength) }
                        else { Ok(stat.size) },
                    _ => false,
                }
            },
            _ => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == match observed {
        Err(error) => Err(error),
        Ok(true) => Err(Error::Append),
        Ok(false) => Ok(()),
    },
))]
pub(super) fn require_positioned(observed: Result<bool, Error>) -> Result<(), Error> {
    if observed? { Err(append()) } else { Ok(()) }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures retains(old(io),final(io)), unchanged_slots(old(io),final(io)),
        sampled(current_slots(final(io)),final(io).history()[old(io).history().len() as int]),
        admitted(abi(),old(io).history().len(),final(io).history(),slot(file),expected,r),
))]
pub(super) fn admit<#[cfg(verus_keep_ghost)] I: PathIo>(
    #[cfg(verus_keep_ghost)] io: &mut I,
    file: &File,
    expected: Option<u64>,
) -> Result<u64, Error> {
    let entry = project(status(
        StatusSource::Descriptor(file),
        #[cfg(verus_keep_ghost)]
        io.file_trace(),
    ))?;
    if !entry.regular {
        return Err(not_regular());
    }
    proof_decl! { let ghost observed = *io; }
    let flags = appends(
        file,
        #[cfg(verus_keep_ghost)]
        io.file_trace(),
    );
    proof! {
        crate::native_commit::retain(old(io),&observed,io);
        crate::native_commit::frame_slots(old(io),&observed,io);
        assert(io.history()[old(io).history().len() as int] == observed.history().last());
    }
    require_positioned(project(flags))?;
    let size = entry.version.len();
    if matches!(expected, Some(expected) if expected != size) {
        return Err(changed_length());
    }
    Ok(size)
}

verus! {
    pub open(crate) spec fn opened<I:PathIo>(
        before:&I, after:&I, source:&File, r:Result<Storage<'_,&File>,Error>,
    ) -> bool {
        &&& retains(before,after) && unchanged_slots(before,after)
        &&& sampled(current_slots(after),after.history()[before.history().len() as int])
        &&& match r {
            Ok(Storage::File(open)) => open.file == source && admitted(abi(),before.history().len(),
                after.history(),slot(source),None,Ok(open.size)),
            Err(e) => admitted(abi(),before.history().len(),after.history(),slot(source),None,Err(e)),
            _ => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<'a> Storage<'a, &'a File> {
    /// Borrow an ordinary, byte-addressable regular file whose reported length
    /// describes its contents. Read-only handles support inspection.
    ///
    /// Keep the backing contents, length, and file status flags stable outside
    /// this artifact, including through aliases held by callbacks. Duplicated
    /// descriptors share status flags. A concurrent flag change can race a
    /// positioned write. The partial-prefix guarantee on a failed buffered
    /// write requires a backing store with ordinary buffered file semantics.
    ///
    /// # Errors
    /// Returns an error if descriptor inspection fails, the file is not regular,
    /// or append mode is set.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures opened(old(io),final(io),source,r),))]
    pub fn file<#[cfg(verus_keep_ghost)] I: PathIo>(
        source: &'a File,
        #[cfg(verus_keep_ghost)] io: &mut I,
    ) -> Result<Self, Error> {
        let size = with_actor!(io, admit(source, None))?;
        Ok(Self::File(FileStorage { file: source, size }))
    }
}
