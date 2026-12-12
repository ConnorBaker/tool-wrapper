//! Compose regular input reads and anonymous file ownership for the public helpers.

#[cfg(verus_keep_ghost)]
use super::staged::OpenFile;
use super::staged::{self, Storage};
use crate::read_budget::{self, RegularFiles};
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

verus! {
    #[verifier::prophetic]
    pub(super) open spec fn edited<N,D:Storage<N>,C:FnOnce(&[u8])->Result<Option<Vec<u8>>,D::Error>>(
        storage:&D, end:&D, name:N,
        before:Seq<Arc<D::File>>, after:Seq<Arc<D::File>>, read:Result<Seq<u8>,D::Error>,
        editor:C, pending:Option<C>, result:Result<Option<Vec<u8>>,D::Error>,
    ) -> bool {
        match read {
            Err(e) => pending == Some(editor) && result == Err(e) && after == before && *end == *storage,
            Ok(bytes) => pending is None && exists|input:&[u8],decision:Result<Option<Vec<u8>>,D::Error>|
                input@ == bytes && #[trigger] editor.ensures((input,),decision) &&
                match decision {
                    Err(e) => result == Err(e) && after == before && *end == *storage,
                    Ok(None) => result == Ok(None) && after == before && *end == *storage,
                    Ok(Some(replacement)) => match result {
                        Ok(None) => false,
                        Ok(Some(path)) =>
                            staged::stored(before,after,replacement@,Result::<_,D::Error>::Ok(path))
                            && staged::store_success(storage,end,name,replacement@,*after.last()),
                        Err(e) => after == before && staged::store_error(storage,end,name,replacement@,e),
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
        exists|remaining:usize, read:Result<Seq<u8>,I::Error>|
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
) -> Result<Option<Vec<u8>>, I::Error> {
    let mut remaining = usize::MAX;
    let read = read_budget::regular(reader, path, &mut remaining);
    let bytes = read?;
    let input = bytes.as_slice();
    let editor = pending.take().unwrap();
    let decision = editor(input);
    proof_decl! { let ghost initial = *storage; }
    let result = match decision {
        Err(error) => Err(error),
        Ok(None) => Ok(None),
        Ok(Some(replacement)) => Ok(Some(staged::store(storage, files, name, &replacement)?)),
    };
    proof! {
        assert(editor.ensures((input,),decision));
        assert(edited(&initial,storage,name,
            old(files)@,files@,Ok(bytes@),editor,*pending,result));
    }
    result
}
