//! Compose regular input reads and anonymous file ownership for the public helpers.

#[cfg(verus_keep_ghost)]
use super::staged::OpenFile;
use super::staged::{self, Storage, StoreError, StoreOperation};
use crate::read_budget::ReadError;
use std::sync::Arc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) type ReservedInput<F, E> = Result<(Vec<u8>, F), StoreError<E>>;

verus! {
    pub(super) open spec fn reserved<N,D:Storage<N>>(
        storage:&D, end:&D, name:N, before:Seq<Arc<D::File>>, after:Seq<Arc<D::File>>,
        r:ReservedInput<D::File,D::Error>,
    ) -> bool {
        match r {
            Err(e) => after == before && staged::store_error(storage,end,name,None,e),
            Ok((path, writer)) => {
                let retained = after.last();
                &&& after == before.push(retained)
                &&& !storage.table().contains_key(writer.slot())
                &&& !storage.table().contains_key(retained.slot())
                &&& exists|made:D| #[trigger] staged::created(storage,&made,name,Ok(writer))
                    && staged::copied(&made,end,&writer,Ok(*retained))
                &&& end.releases() == storage.releases()
                &&& staged::names_slot(path@,retained.slot()) && staged::duplicate_of(&writer,&*retained)
                &&& writer.close_on_exec() && writer.bytes().len() == 0 && writer.offset() == 0
            },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures old(storage).releases().is_prefix_of(final(storage).releases()),
        reserved(old(storage),final(storage),name,old(files)@,final(files)@,r),
))]
pub(super) fn reserve<N, D: Storage<N>>(
    storage: &mut D,
    files: &mut Vec<Arc<D::File>>,
    name: N,
) -> ReservedInput<D::File, D::Error> {
    let file = match storage.create(name) {
        Ok(file) => file,
        Err(source) => {
            return Err(StoreError {
                operation: StoreOperation::Create,
                source,
            });
        }
    };
    proof_decl! { let ghost made = *storage; }
    proof! { assert(staged::created(old(storage),storage,name,Ok(file))); }
    let retained = match storage.above_stdio(&file) {
        Ok(retained) => retained,
        Err(error) => {
            proof_decl! { let ghost discarded = file; }
            proof! { assert(staged::copied(&made,storage,&file,Err(error))); }
            storage.release(file);
            proof! {
                assert(storage.table() =~= old(storage).table());
                assert(staged::copy_then_release::<N,D>(&made,storage,discarded,Err(error)));
            }
            return Err(StoreError {
                operation: StoreOperation::Duplicate,
                source: error,
            });
        }
    };
    let path = staged::register(files, Arc::new(retained));
    Ok((path, file))
}

/// The operation that prevented a staged rewrite from completing.
#[derive(Debug)]
pub enum RewriteError<E = std::io::Error> {
    /// The input was rejected before the editor ran.
    Read(ReadError<E>),
    /// The editor failed on the complete input.
    Edit(E),
    /// Storing the requested replacement failed.
    Store(StoreError<E>),
}

impl<E> RewriteError<E> {
    /// The original I/O error, if an operation supplied one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r==self.original(),))]
    pub fn io_error(&self) -> Option<&E> {
        match self {
            Self::Read(read) => read.io_error(),
            Self::Edit(e) | Self::Store(StoreError { source: e, .. }) => Some(e),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl RewriteError {
    /// Return the original I/O error or preserve a rejected input as its payload.
    pub fn into_io_error(self) -> std::io::Error {
        match self {
            Self::Read(read) => read.into_io_error(),
            Self::Edit(e) | Self::Store(StoreError { source: e, .. }) => e,
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl<E: std::fmt::Display> std::fmt::Display for RewriteError<E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Read(read) => read.fmt(f),
            Self::Edit(e) | Self::Store(StoreError { source: e, .. }) => e.fmt(f),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl<E: std::error::Error + 'static> std::error::Error for RewriteError<E> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        self.io_error().map(|e| e as _)
    }
}

verus! {
    impl<E> RewriteError<E> {
        pub open spec fn original(&self) -> Option<&E> {
            match self {
                Self::Read(e) => e.original(),
                Self::Edit(e) | Self::Store(StoreError { source: e, .. }) => Some(e),
            }
        }
    }
}
