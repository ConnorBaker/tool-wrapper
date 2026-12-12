//! Compose regular input reads and anonymous file ownership for the public helpers.

#[cfg(verus_keep_ghost)]
use super::staged::OpenFile;
use super::staged::{self, Storage};
use crate::read_budget::{self, ReadError, RegularFiles};
use std::sync::Arc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
    pub(super) open spec fn reserved<N,D:Storage<N>>(
        storage:&D, end:&D, name:N, before:Seq<Arc<D::File>>, after:Seq<Arc<D::File>>,
        r:Result<(Vec<u8>,D::File),D::Error>,
    ) -> bool {
        match r {
            Err(e) => after == before && end.table() == storage.table() &&
                (staged::created(storage,end,name,Err(e)) || exists|writer:D::File, made:D|
                    #[trigger] staged::created(storage,&made,name,Ok(writer)) &&
                        staged::copy_then_release::<N,D>(&made,end,writer,Err(e))),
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
) -> Result<(Vec<u8>, D::File), D::Error> {
    let file = storage.create(name)?;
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
            return Err(error);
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
    Store(E),
}

impl<E> RewriteError<E> {
    /// The original I/O error, if an operation supplied one.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r==self.original(),))]
    pub fn io_error(&self) -> Option<&E> {
        match self {
            Self::Read(read) => read.io_error(),
            Self::Edit(e) | Self::Store(e) => Some(e),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl RewriteError {
    /// Return the original I/O error or preserve a rejected input as its payload.
    pub fn into_io_error(self) -> std::io::Error {
        match self {
            Self::Read(read) => read.into_io_error(),
            Self::Edit(e) | Self::Store(e) => e,
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl<E: std::fmt::Display> std::fmt::Display for RewriteError<E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Read(read) => read.fmt(f),
            Self::Edit(e) | Self::Store(e) => e.fmt(f),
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
                Self::Edit(e) | Self::Store(e) => Some(e),
            }
        }
    }
}

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn edited<N,D:Storage<N>,C:FnOnce(&[u8])->Result<Option<Vec<u8>>,D::Error>>(
        storage:&D, end:&D, name:N,
        before:Seq<Arc<D::File>>, after:Seq<Arc<D::File>>, read:Result<Seq<u8>,ReadError<D::Error>>,
        editor:C, pending:Option<C>, result:Result<Option<Vec<u8>>,RewriteError<D::Error>>,
    ) -> bool {
        match read {
            Err(e) => pending == Some(editor) && result == Err(RewriteError::Read(e)) && after == before && *end == *storage,
            Ok(bytes) => pending is None && exists|input:&[u8],decision:Result<Option<Vec<u8>>,D::Error>|
                input@ == bytes && #[trigger] editor.ensures((input,),decision) &&
                match decision {
                    Err(e) => result == Err(RewriteError::Edit(e)) && after == before && *end == *storage,
                    Ok(None) => result == Ok(None) && after == before && *end == *storage,
                    Ok(Some(replacement)) => match result {
                        Ok(None) => false,
                        Ok(Some(path)) =>
                            staged::stored(before,after,replacement@,Result::<_,D::Error>::Ok(path))
                            && staged::store_success(storage,end,name,replacement@,*after.last()),
                        Err(RewriteError::Store(e)) => after == before && staged::store_error(storage,end,name,replacement@,e),
                        _ => false,
                    }
                },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(reader).events().len() == 0, (*old(pending)) is Some,
        forall|input:&[u8]| #[trigger] (*old(pending))->Some_0.requires((input,)),
    ensures final(reader).origin()==old(reader).origin(), final(reader).recorded(),
        old(storage).releases().is_prefix_of(final(storage).releases()),
        exists|remaining:usize, read:Result<Seq<u8>,ReadError<I::Error>>|
            #[trigger] read_budget::read_result::<I>(final(reader).events(),path@,usize::MAX,remaining,read)
            && edited(old(storage),final(storage),name,
                old(files)@,final(files)@,read,(*old(pending))->Some_0,*final(pending),r),
))]
pub(super) fn rewrite<
    N,
    I: RegularFiles,
    D: Storage<N, Error = I::Error>,
    C: FnOnce(&[u8]) -> Result<Option<Vec<u8>>, I::Error>,
>(
    reader: &mut I,
    storage: &mut D,
    files: &mut Vec<Arc<D::File>>,
    name: N,
    path: &[u8],
    pending: &mut Option<C>,
) -> Result<Option<Vec<u8>>, RewriteError<I::Error>> {
    let mut remaining = usize::MAX;
    let bytes = match read_budget::regular(reader, path, &mut remaining) {
        Ok(bytes) => bytes,
        Err(error) => return Err(RewriteError::Read(error)),
    };
    let input = bytes.as_slice();
    let editor = pending.take().unwrap();
    let decision = editor(input);
    proof_decl! { let ghost initial = *storage; }
    let result = match decision {
        Err(error) => Err(RewriteError::Edit(error)),
        Ok(None) => Ok(None),
        Ok(Some(replacement)) => match staged::store(storage, files, name, &replacement) {
            Ok(path) => Ok(Some(path)),
            Err(error) => Err(RewriteError::Store(error)),
        },
    };
    proof! {
        assert(editor.ensures((input,),decision));
        assert(edited(&initial,storage,name,
            old(files)@,files@,Ok(bytes@),editor,*pending,result));
    }
    result
}
